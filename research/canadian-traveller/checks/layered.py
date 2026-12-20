"""Exact tiny-map verification of the layered strategy and both threshold laws.

Only this checker enumerates paths. It uses raw edge IDs and a separate
interpreter based on lists of routes, intersections and undirected cuts.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from itertools import batched, combinations, permutations, product
import json
from math import lcm
from multiprocessing import get_context
from pathlib import Path
from random import Random

from ctp.graph import Graph
from ctp.layered import prepare, LayeredTraveller, thresholds, certificate
from ctp.sim import World, audit


def need(value, why):
    if not value:
        raise ValueError(why)


def walk(dag, closed, log, success):
    """Check physical and potential lengths independently on an action log."""
    tail = dict(dag.arcs)
    discovered = set()
    stack = []
    v = dag.s
    distance = charge = 0
    retreat = False
    for e, ok in log:
        need(v != dag.t and type(e) is int and e in tail and e not in discovered,
             "invalid step or repeated failure")
        u, w, length = dag.graph.edges[e]
        need(v in (u, w) and type(ok) is bool and ok == (e not in closed),
             "nonincident step or incorrect status")
        head = u if v == w else w
        need(length <= abs(dag.h[head] - dag.h[v]), "invalid potential")
        if not ok:
            need(v == tail[e], "failure on reverse step")
            discovered.add(e)
            retreat = True
            continue
        if v == tail[e]:
            stack.append(e)
            retreat = False
        else:
            need(retreat and stack and stack.pop() == e, "unpaid or non-LIFO retreat")
            charge += dag.h[v] - dag.h[head]
        distance += length
        v = head
    need(v == (dag.t if success else dag.s), "wrong destination")
    need(charge <= sum(dag.h[tail[e]] for e in discovered), "excessive level decrease")
    need(distance <= success * dag.L + 2 * charge, "excessive physical length")
    if success:
        need(audit(dag.graph, dag.s, dag.t, closed, log) == distance, "audit mismatch")
    return distance, charge, discovered


def law_from_limits(levels):
    """Solve the piecewise linear mass constraint from its values at breakpoints."""
    if not levels:
        return F(0), ()
    def masses(b):
        return tuple(2 * max(x - max(y, b), F(0)) / x
                     for x, y in zip(levels, [F(0), *levels]))
    prev = F(0)
    large = sum(masses(prev))
    for x in levels:
        small = sum(masses(x))
        if small <= 1:
            b = prev + (large - 1) * (x - prev) / (large - small)
            return b, masses(b)
        large, prev = small, x
    raise ValueError("failed to interpolate law")


class Draw(Exception):
    pass


class Bits:
    def __init__(self, tape, width=1):
        self.tape = iter(tape)
        self.width = width

    def getrandbits(self, n):
        need(n == self.width, "wrong draw width")
        value = next(self.tape, None)
        if value is None:
            raise Draw()
        return value

    def done(self):
        need(next(self.tape, None) is None, "unused random bits")


def check_law(dag, levels):
    law = thresholds(dag)
    b, weights = law_from_limits(levels)
    need(law.levels == levels and law.b == b and law.masses == weights, "wrong mass law")
    if not levels:
        need(not law.counts and law.bits == law.rounded_cap == 0, "direct-link law")
        for exact in [True, False]:
            need(law.draw(Bits(()), exact=exact) == 1, "wrong default threshold")
        return {F(1): (F(1), F(1))}, 0
    M = 1
    while M < 16 * len(levels):
        M *= 2
    den = lcm(*(w.denominator for w in weights))
    actual = Counter()
    for word in range(M):
        src = Bits([word], M.bit_length() - 1)
        actual[law.draw(src)] += 1
        src.done()
    need(law.counts == tuple(actual[x] for x in levels), "draw does not match buckets")
    prefix = F(0)
    charge = F(0)
    cap = F(0)
    result = {}
    for i, (x, w) in enumerate(zip(levels, weights, strict=True)):
        prefix += w
        need(sum(actual[y] for y in levels[:i+1]) == int(prefix * M), "rounding rule")
        q = F(actual[x], M)
        result[x] = (w, q)
        charge += x * q / 2
        cap = max(cap, x - charge)
        if w:
            for code in [int((prefix - w) * den), int(prefix * den) - 1]:
                src = Bits([code] if den > 1 else [], (den - 1).bit_length())
                need(law.draw(src, exact=True) == x, "exact draw mismatch")
                src.done()
    need(prefix == 1 and cap == law.rounded_cap and cap <= b + levels[-1] / (2 * M),
         "bad rounded certificate")
    return result, M


def paths(out, s, t, allowed, known):
    if s == t:
        yield ()
        return
    for e, v in out[s]:
        if e not in known and v in allowed:
            for path in paths(out, v, t, allowed - {s}, known):
                yield (e,) + path


def raw_plan(graph, s, t, directed):
    out = defaultdict(list)
    for e, (u, v, _) in enumerate(graph.edges):
        out[u].append((e, v))
        if not directed:
            out[v].append((e, u))
    routes = list(paths(out, s, t, set(range(graph.n)) - {s}, set()))
    if not directed and routes:
        lengths = {p: sum(graph.edges[e][2] for e in p) for p in routes}
        routes = [p for p, length in lengths.items() if length == min(lengths.values())]
    tail = {}
    head = {}
    h = {s: 0}
    for route in routes:
        u, length = s, 0
        for e in route:
            a, b, w = graph.edges[e]
            need(tail.setdefault(e, u) == u, "inconsistent orientations")
            u = b if u == a else a
            head[e] = u
            length += w
            h[u] = max(h.get(u, 0), length)
    return routes, tail, head, h


def oracle(dag, routes, tail, head, cut, attempt, bits, corridors=False):
    out = defaultdict(list)
    if dag.s == dag.t:
        return True
    approaches = defaultdict(set)
    degrees = Counter(tail.values())
    physical = tail
    tail = {}
    high = set()
    for path in routes:
        j = next(i for i, e in enumerate(path) if dag.h[head[e]] >= cut)
        if corridors:
            while j > 0 and degrees[physical[path[j]]] == 1:
                j -= 1
            portal = -1 - path[j]
        else:
            portal = head[path[j]]
            j += 1
        approaches[portal].add(path[:j])
        high.add(portal)
        for i in range(j, len(path)):
            e = path[i]
            u = portal if i == j else physical[e]
            need(tail.setdefault(e, u) == u, "inconsistent suffix split")
            high.add(head[e])
    for e, u in tail.items():
        out[u].append((e, head[e]))
    known = set()
    stack = []

    def back(depth):
        while len(stack) > depth:
            need(attempt(stack.pop()), "closed reverse link")

    def advance(path, depth):
        for e in path:
            if attempt(e):
                stack.append(e)
            else:
                known.add(e)
                back(depth)
                return False
        return True

    def suffixes(v, port, high):
        return sorted(paths(out, v, port, high - {v}, known))

    def finish(v, port, high):
        while available := suffixes(v, port, high):
            if advance(available[0], len(stack)):
                return True
        back(0)
        return False

    def run(high, port):
        while True:
            candidates = {}
            arc_set = set()
            for v in high & approaches.keys():
                prefixes = [p for p in approaches[v] if not known.intersection(p)]
                available = suffixes(v, port, high)
                if available and prefixes:
                    required = set.intersection(*map(set, available))
                    candidates[v] = min(prefixes), required
                    for route in available:
                        arc_set.update(route)
            if not candidates:
                return False
            direct = [v for v, (_, must) in candidates.items() if not must]
            if direct:
                g = min(direct)
                need(g == port or dag.h[g] >= cut, "low direct finish")
                if advance(candidates[g][0], 0) and finish(g, port, high):
                    return True
                continue
            break

        def key(e):
            return dag.h[physical[e]], e

        gate = min((max(must, key=key) for _, must in candidates.values()), key=key)
        y, g = tail[gate], head[gate]
        # Independent undirected component check after removing the gate.
        adj = defaultdict(set)
        for e in arc_set - {gate}:
            adj[tail[e]].add(head[e])
            adj[head[e]].add(tail[e])
        inside = {y}
        queue = [y]
        for u in queue:
            queue.extend(adj[u] - inside)
            inside.update(adj[u])
        outside = ({head[e] for e in arc_set} | {tail[e] for e in arc_set}) - inside
        need(g in outside and port in outside, "not a bridge")
        need(g == port or dag.h[g] >= cut, "low strong exit")
        need(not set.intersection(*map(set, suffixes(g, port, outside))), "bad exit")
        first = bits.getrandbits(1)
        for right in (first, 1 - first):
            if right:
                if run(outside, port):
                    return True
            elif suffixes(g, port, outside) and run(inside, y):
                if advance((gate,), 0) and finish(g, port, outside):
                    return True
        return False

    return run(high, dag.t)


def tree(dag, closed, p, routes, tail, head, promised, corridors=False):
    work = [()]
    total = charge = distance = F(0)
    leaves = actions = 0
    while work:
        tape = work.pop()
        world = World(dag.graph, dag.s, dag.t, closed)
        bits = Bits(tape)
        tr = LayeredTraveller(dag.graph, dag.s, dag.t, world.attempt, bitsource=bits)
        try:
            result = tr.phase(dag, p, corridors=corridors)
        except Draw:
            bound = len(dag.arcs) if corridors else len(dag.order) - 1
            need(len(tape) < bound, "too many splits")
            work.extend([tape + (1,), tape + (0,)])
            continue
        bits.done()
        second = World(dag.graph, dag.s, dag.t, closed)
        otherbits = Bits(tape)
        other = oracle(dag, routes, tail, head, p * dag.L, second.attempt, otherbits, corridors)
        otherbits.done()
        need(result is other is promised and world.log == second.log, "route-list mismatch")
        d, c, found = walk(dag, closed, world.log, promised)
        need(found == tr.known and tr.pos == world.position and d == world.length,
             "inconsistent traveller state")
        if not promised:
            need(all(found.intersection(path) for path in routes), "false exhaustion")
        weight = F(1, 1 << len(tape))
        total += weight
        charge += weight * c
        distance += weight * d
        leaves += 1
        actions += len(world.log)
    need(total == 1, "split probability mass")
    return distance, charge, leaves, actions


def checked_plan(graph, s, t, directed):
    routes, tail, head, h = raw_plan(graph, s, t, directed)
    arcs = [(e, x) for e, (x, y, w) in enumerate(graph.edges)] if directed else None
    try:
        dag = prepare(graph, s, t, arcs=arcs)
    except ValueError:
        if routes:
            raise
        return None
    need(routes and h == dag.h and dag.L == h[t] and dict(dag.arcs) == tail,
         "public plan differs from complete path list")
    rank = {v: j for j, v in enumerate(dag.order)}
    need(rank.keys() == h.keys() and len(rank) == len(dag.order)
         and all(rank[u] < rank[head[e]] for e, u in tail.items()), "bad vertex order")
    need(dag.out.keys() == h.keys() and
         sorted((e, u, v) for u in dag.out for e, v in dag.out[u]) ==
         sorted((e, u, head[e]) for e, u in tail.items()), "bad public adjacency")
    return dag, routes, tail, head, h


def check(graph, s, t, closed, directed):
    """One graph, terminal pair, closure set and public planning convention."""
    plan = checked_plan(graph, s, t, directed)
    if plan is None:
        return Counter(no_plan=1), None
    dag, routes, tail, head, h = plan
    active = closed & tail.keys()
    promised = any(not closed.intersection(p) for p in routes)
    stats = Counter(promised=int(promised), exhausted=int(not promised))
    levels = tuple(sorted({F(h[u], h[t]) for u in tail.values() if h[u]}))
    law, words = check_law(dag, levels)
    stats["words"] = words
    stats["routes"] = len(routes)
    mean = [F(0), F(0)]
    for p in sorted(set(levels) | {F(1)}):
        distance, charge, leaves, actions = tree(dag, closed, p, routes, tail, head, promised)
        stats.update(thresholds=1, leaves=leaves, actions=actions)
        if promised:
            cut = p * dag.L
            limit = sum(h[tail[e]] - (cut / 2 if h[tail[e]] >= cut else 0) for e in active)
            need(charge <= limit, "fixed threshold charge")
            for i, r in enumerate(law.get(p, (0, 0))):
                mean[i] += distance * r
    if not promised:
        return stats, None
    for i, expected in enumerate(mean):
        costs = {}
        for e, u in tail.items():
            credit = sum(p * h[t] * weights[i] for p, weights in law.items() if p*h[t] <= h[u])
            costs[e] = 2*h[u] - credit
        bound = dag.L + sum(costs[e] for e in active)
        ceiling = dag.L + sum(sorted(costs.values(), reverse=True)[:len(active)])
        need(expected <= bound <= ceiling == certificate(dag, len(active), exact=i == 0),
             "averaged bound or public certificate mismatch")
    if not active:
        return stats, None
    excess = (mean[1] / dag.L - 1) / len(active)
    witness = dict(graph=graph.edges, s=s, t=t, closed=sorted(closed), L=dag.L,
                   directed=directed, means=list(map(str, mean)), slope=str(excess))
    return stats, (excess, witness)


def layouts(n, weights, directed):
    """For each pair choose absent, open of any weight or closed of any weight."""
    pairs = list(combinations(range(n), 2))
    codes = [0, *weights, *(-w for w in weights)]
    for state in product(codes, repeat=len(pairs)):
        edges = []
        closed = set()
        for (u, v), w in zip(pairs, state):
            if w:
                if w < 0:
                    closed.add(len(edges))
                edges.append((u, v, abs(w)))
        for s, t in ([(0, n-1)] if directed else permutations(range(n), 2)):
            yield n, edges, s, t, closed, directed


def extra(full):
    examples = [
        [(0, 1, 5), (0, 2, 6), (1, 3, 2), (3, 4, 1), (4, 5, 2), (3, 5, 3), (2, 4, 2)],
        [(0, 1, 50), (0, 2, 60), (1, 3, 20), (2, 3, 10), (3, 5, 30), (3, 5, 30),
         (0, 4, 49), (4, 5, 51)],
        [(0, 1, 2), (1, 2, 1), (1, 2, 1), (2, 3, 1), (2, 3, 1)],
    ]
    for edges in examples:
        n = 1 + max(v for u, v, w in edges)
        for mask in range(1 << len(edges)):
            closed = {e for e in range(len(edges)) if (mask >> e) & 1}
            for directed in [True, False]:
                yield n, edges, 0, n - 1, closed, directed
    rng = Random(80549)
    for _ in range(3000 if full else 25):
        n = rng.randint(4, 8)
        order = list(range(n))
        rng.shuffle(order)
        h = [0]
        for i in range(n - 1):
            h.append(h[-1] + rng.randint(1, 9))
        edges = []
        for i, j in combinations(range(n), 2):
            count = (int(j == i+1) + (rng.randrange(5) < 2) + (rng.randrange(15) == 0))
            edges.extend((order[i], order[j], h[j]-h[i]) for _ in range(count))
        rng.shuffle(edges)
        closed = {e for e in range(len(edges)) if rng.randrange(5) < 2}
        yield n, edges, order[0], order[-1], closed, True


def batch(items, verifier=check):
    total = Counter()
    worst = None
    for args in items:
        n, edges, s, t, closed, directed = args
        try:
            stats, witness = verifier(Graph(n, edges), s, t, closed, directed)
        except Exception as exc:
            raise ValueError(args) from exc
        total.update(stats)
        if witness and (worst is None or witness[0] > worst[0]):
            worst = witness
    return total, worst


def study(full, jobs, verify_batch=batch):
    panels = {"multigraphs": extra(full)}
    for n in range(2, 5 if full else 4):
        for directed in (True, False):
            label = ("forward" if directed else "shortest") + str(n)
            panels[label] = layouts(n, (1, 2), directed)
    if full:
        panels["forward5_unit"] = layouts(5, (1,), True)
    report = dict(full=full, seed=80549, panels={}, total=Counter())
    with ProcessPoolExecutor(jobs, mp_context=get_context("spawn")) as pool:
        for label, cases in panels.items():
            counts = Counter()
            worst = None
            for stats, witness in pool.map(verify_batch, batched(cases, 128)):
                counts.update(stats)
                if witness and (worst is None or witness[0] > worst[0]):
                    worst = witness
            report["panels"][label] = dict(counts=counts, worst=worst and worst[1])
            report["total"].update(counts)
            print(label, counts, flush=True)
    print(report["total"])
    return report


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--full", action="store_true")
    cli.add_argument("--jobs", type=int, default=1, choices=range(1, 13))
    cli.add_argument("--output", type=Path)
    args = cli.parse_args()
    result = study(args.full, args.jobs)
    if args.output:
        args.output.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
