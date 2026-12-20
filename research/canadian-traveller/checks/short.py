"""Audit the quarter-radius rule by exact expansion of cap and order choices.

The distance oracle uses Floyd-Warshall. The outer process advances the grid
one cap at a time, unlike the solver, and combines equal histories only after
paying their realized costs. No sampled order decisions or floating point.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
import json
from multiprocessing import get_context
from pathlib import Path

from ctp.short import ShortTraveller
from ctp.sim import World

from .exhaustive import distances, graph_words

MODES = (("left", 1), ("right", 1), ("exit", 2))
R = F(1089, 1024)


def _require(condition, message):
    if not condition:
        raise AssertionError(message)


def _audit(g, s, t, w, tr, success, known, cap, opt):
    pos, total, observed = s, 0, set(known)
    for e, passed in w.log:
        g.validate_edge(e)
        u, v, length = g.edges[e]
        _require(pos in (u, v) and pos != t, "illegal movement")
        _require(passed is (e not in w.blocked) and e not in observed, "invalid observation")
        if passed:
            total += length
            pos = u if pos == v else v
        else:
            observed.add(e)
    _require(tr.known == observed and w.position == tr.pos == pos and total == w.length,
             "inconsistent history")
    _require(success is (pos == t), "wrong outcome")
    if success:
        _require(total >= opt, "impossibly cheap arrival")
    else:
        _require(pos == s and cap < opt, "bad exhaustion")
        _require(distances(g.n, g.edges, observed)[0][s][t] > cap, "feasible plan left")
    new = len(observed) - len(known)
    late = sum(event[0] == "late" for event in w.notes)
    _require(late <= new, "late trip without a new observation")
    _require(2 * total <= cap * (3 * new + late + 2 * success), "trip accounting")
    return late


def phase_distribution(g, s, t, blocked, cap, opt, known=frozenset()):
    """Audit all three orders, including partially informed starts."""
    blocked, known = frozenset(blocked), frozenset(known)
    if not known <= blocked:
        raise ValueError("history contains an open road")
    rows, weighted_cost, weighted_late = [], 0, 0
    for order, weight in MODES:
        w = World(g, s, t, blocked)
        tr = ShortTraveller(g, s, t, w.attempt, notes=w.notes)
        tr.known.update(known)
        success = tr.phase(cap, order)
        late = _audit(g, s, t, w, tr, success, known, cap, opt)
        rows.append((F(weight, 4), success, w.length, frozenset(tr.known)))
        weighted_cost += weight * w.length
        weighted_late += weight * late
    if cap >= opt:
        k = len(blocked - known)
        _require(weighted_late <= 3 * k, "too many late trips")
        _require(2 * weighted_cost <= cap * (8 + 15 * k), "covering phase bound")
    return tuple(rows)


@lru_cache(512)
def _caps(d, opt, shift):
    cap = d * shift
    result = [cap]
    while cap < opt:
        cap *= R
        result.append(cap)
    return tuple(result)


def _expand(g, s, t, blocked, d, opt):
    stats, mean = Counter(), F(0)
    optimistic = {frozenset(): d}
    for shift in (F(1), F(33, 32)):
        states = Counter({frozenset(): F(1)})
        paid, won = F(0), F(0)
        caps = _caps(d, opt, shift)
        for cap in caps:
            nxt = Counter()
            for known, mass in states.items():
                if known not in optimistic:
                    optimistic[known] = distances(g.n, g.edges, known)[0][s][t]
                if optimistic[known] > cap:
                    nxt[known] += mass
                    continue
                rows = phase_distribution(g, s, t, blocked, cap, opt, known)
                stats["phases"] += 1
                stats["with_history"] += int(bool(known))
                stats["covered"] += int(cap >= opt)
                for p, success, cost, final in rows:
                    stats["walks"] += 1
                    paid += mass * p * cost
                    if success:
                        stats["early_successes"] += int(cap < opt)
                        won += mass * p
                    else:
                        stats["exhaustions"] += 1
                        nxt[final] += mass * p
            states = nxt
            if not states:
                break
        _require(not states and won == 1, "missing probability")
        _require(paid <= (R + 2 * len(blocked)) * caps[-1] / R, "conditional bound")
        mean += paid / 2
    _require(opt <= mean <= (F(2145, 2048) + F(65, 33) * len(blocked)) * opt, "mean bound")
    return mean, stats


def expected(g, s, t, blocked):
    """Return mean in integer graph units (divide by g.scale) and audit counts."""
    g.validate_vertex(s)
    g.validate_vertex(t)
    blocked = frozenset(blocked)
    for e in blocked:
        g.validate_edge(e)
    if s == t:
        return F(0), Counter()
    dist, sentinel = distances(g.n, g.edges, blocked)
    if dist[s][t] == sentinel:
        raise ValueError("no surviving route")
    d = distances(g.n, g.edges, ())[0][s][t]
    return _expand(g, s, t, blocked, d, dist[s][t])


def _batch(args):
    n, weights, prefix = args
    stats, high, witness = Counter(), F(0), None
    for g, failed in graph_words(n, weights, prefix):
        stats["assignments"] += 1
        dt, sentinel = distances(n, g.edges, failed)
        d0 = distances(n, g.edges, ())[0] if failed else dt
        for s, t in permutations(range(n), 2):
            opt = dt[s][t]
            if opt == sentinel:
                stats["unreachable_pairs"] += 1
                continue
            stats["feasible_pairs"] += 1
            try:
                mean, counts = _expand(g, s, t, failed, d0[s][t], opt)
            except Exception as exc:
                raise RuntimeError((g.edges, s, t, failed)) from exc
            stats.update(counts)
            if mean > opt * high:
                high = mean / opt
                witness = dict(edges=g.edges, failures=sorted(failed), s=s, t=t,
                               mean=str(mean), opt=opt)
    return stats, high, witness


def _family(n, weights, executor):
    alphabet = (0, *weights, *(-w for w in weights))
    size = n * (n - 1) // 2
    tasks = ((n, weights, p) for p in product(alphabet, repeat=min(size, 3)))
    rows = map(_batch, tasks) if executor is None else executor.map(_batch, tasks)
    keys = ("assignments", "feasible_pairs", "unreachable_pairs", "phases", "walks",
            "with_history", "covered", "early_successes", "exhaustions")
    stats, high, witness = Counter(dict.fromkeys(keys, 0)), F(0), None
    for counts, value, case in rows:
        stats.update(counts)
        if value > high:
            high, witness = value, case
    _require(stats["assignments"] == len(alphabet)**size, "incomplete assignment enumeration")
    _require(stats["feasible_pairs"] + stats["unreachable_pairs"] == 2 * size * stats["assignments"],
             "incomplete pair enumeration")
    _require(stats["walks"] == 3 * stats["phases"], "missing order")
    return dict(n=n, weights=weights, **stats, max_ratio=str(high), witness=witness)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    cases = [(n, (1, 2, 8)) for n in (2, 3)]
    if args.full:
        cases.extend([(4, (1, 2, 8)), (4, (1, 31, 32)), (5, (1,))])
    results = []

    def execute(pool):
        for n, weights in cases:
            record = _family(n, weights, pool)
            results.append(record)
            print(json.dumps(record, sort_keys=True), flush=True)

    if args.jobs == 1:
        execute(None)
    else:
        with ProcessPoolExecutor(args.jobs, mp_context=get_context("spawn")) as pool:
            execute(pool)
    if args.output:
        args.output.write_text(json.dumps(results, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
