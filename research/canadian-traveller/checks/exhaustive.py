"""Enumerate physical failures and certify walk properties and branch inequalities.

Run from the project root with python3 -m checks.exhaustive --help.
Uses Floyd-Warshall as an independent distance reference. Does not sample branches.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, permutations, product
from multiprocessing import get_context
import json
from pathlib import Path

from ctp.graph import Graph
from ctp.policy import Traveller
from ctp.sim import World, audit


ORDERS = ("left", "right", "exit")


def distances(n, edges, failed):
    """An upper sentinel larger than every simple path."""
    no_route = sum(w for u, v, w in edges) + 1
    d = [[no_route] * n for _ in range(n)]
    for u in range(n):
        d[u][u] = 0
    for i, (u, v, w) in enumerate(edges):
        if i not in failed:
            d[u][v] = d[v][u] = min(w, d[u][v])
    for k in range(n):
        for row in d:
            to_k = row[k]
            for v in range(n):
                cand = to_k + d[k][v]
                if cand < row[v]:
                    row[v] = cand
    return d, no_route


def check_one(g, s, t, blocked, cap, order, opt, known=frozenset(), notes=None):
    world = World(g, s, t, blocked)
    alg = Traveller(g, s, t, world.attempt, notes=notes)
    alg.known.update(known)
    success = alg.phase(cap, order)
    cost = world.length
    recorded = {e for e, ok in world.log if not ok}
    assert alg.known == (known | recorded) and recorded.isdisjoint(known)
    assert success == (world.position == t)
    if success:
        assert opt <= cost
        assert audit(g, s, t, blocked, world.log) == cost
    else:
        assert cap < opt and world.position == s
        # Audit the walk manually because the traveller has returned to s.
        pos, total, seen = s, 0, set()
        for e, ok in world.log:
            u, v, w = g.edges[e]
            assert pos in (u, v) and pos != t and ok == (e not in blocked)
            if ok:
                total += w
                pos = u if pos == v else v
            else:
                assert e not in seen
                seen.add(e)
        assert (pos, total) == (s, cost)
        d, _ = distances(g.n, g.edges, alg.known)
        assert d[s][t] > cap
    assert cost <= cap * (2 * len(recorded) + int(success))
    return success, cost, frozenset(alg.known)


@lru_cache(None)
def caps(d, opt):
    return tuple(sorted({d, opt, Fraction(8 * opt, 7)}))


def graph_words(n, weights, prefix):
    pairs = tuple(combinations(range(n), 2))
    alphabet = (0, *weights, *(-w for w in weights))
    for suffix in product(alphabet, repeat=len(pairs) - len(prefix)):
        edges, failed = [], set()
        for (u, v), w in zip(pairs, prefix + suffix):
            if w:
                if w < 0:
                    failed.add(len(edges))
                edges.append((u, v, abs(w)))
        yield Graph(n, edges), frozenset(failed)


def batch(arg):
    n, weights, prefix = arg
    out = Counter()
    for g, failed in graph_words(n, weights, prefix):
        out['assignments'] += 1
        dt, sentinel = distances(n, g.edges, failed)
        d0 = distances(n, g.edges, ())[0] if failed else dt
        for s, t in permutations(range(n), 2):
            opt = dt[s][t]
            if opt == sentinel:
                out['unreachable_pairs'] += 1
                continue
            out['feasible_pairs'] += 1
            for cap in caps(d0[s][t], opt):
                out['caps'] += 1
                total = 0
                for order in ORDERS:
                    try:
                        win, cost, marked = check_one(g, s, t, failed, cap, order, opt)
                    except Exception as exc:
                        raise RuntimeError((g.edges, failed, s, t, cap, order)) from exc
                    out['branches'] += 1
                    out['failures_recorded'] += len(marked)
                    out['early_successes'] += int(win and cap < opt)
                    out['exhaustions'] += int(not win)
                    total += cost
                if cap >= opt:
                    # A with probability 2/3 and its direction with 1/2,
                    # B with 1/3. These three exhaustive branches have equal mass.
                    assert 4*total <= (12 + 21*len(failed))*cap, (g.edges, failed, s, t, cap)
                    out['proved_phase_inequalities'] += 1
    return out


def run_set(n, weights, executor):
    alphabet = (0, *weights, *(-w for w in weights))
    prefix_size = min(n*(n-1)//2, 3)
    work = [(n, weights, p) for p in product(alphabet, repeat=prefix_size)]
    items = map(batch, work) if executor is None else executor.map(batch, work)
    out = sum(items, Counter())
    assert out['assignments'] == len(alphabet)**(n*(n-1)//2)
    assert out['feasible_pairs'] + out['unreachable_pairs'] == n*(n-1)*out['assignments']
    assert out['branches'] == 3*out['caps']
    return dict(n=n, weights=weights, **out)


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    cases = [(2, (1, 2)), (3, (1, 2)), (4, (1, 2))]
    if args.full:
        cases += [(2, (1, 8, 17)), (3, (1, 8, 17)), (4, (1, 8, 17)), (5, (1,))]
    records = []
    def execute(executor):
        for n, weights in cases:
            rec = run_set(n, weights, executor)
            records.append(rec)
            print(json.dumps(rec, sort_keys=True), flush=True)
    if args.jobs == 1:
        execute(None)
    else:
        with ProcessPoolExecutor(args.jobs, mp_context=get_context("spawn")) as pool:
            execute(pool)
    if args.output:
        args.output.write_text(json.dumps(records, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
