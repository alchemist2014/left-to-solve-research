"""Brute-force check of the two-closure DAG argument in ../extremal.md.

Python 3.11+, only the standard library. Run without -O.
The graph has topologically numbered vertices and edges (tail, head, unique id).
An integer h distinguishes low vertices v<h from high ones v>=h. The graph
check does not need any particular edge lengths or vertex levels. Each descent
is charged at a worst-case bound valid for all increasing levels in its class.

Unlike the polynomial-time proof, this finite check enumerates all directed
paths to obtain reachability, compulsory edges, flows and route choices. For
each first failure it compiles an observable recovery before testing worlds,
then checks every positive-probability branch and the uniform mean. After a
second failure the whole world is known. It then searches for a high reverse
path to a vertex from which the target is reachable, or a full return.
"""
from __future__ import annotations

import argparse
from collections import Counter
from functools import reduce
from itertools import combinations, combinations_with_replacement, product
import json
from operator import and_
from random import Random

if not __debug__:
    raise RuntimeError("Do not disable assertions")

diagnostics = Counter()


def vertices(p):
    return [p[0][0]] + [e[1] for e in p]


def cut(p, v):
    """Split a nonempty path at vertex v."""
    k = vertices(p).index(v)
    return p[:k], p[k:]


def prefix(p, edge):
    return p[:p.index(edge)]


def compulsory(paths):
    assert paths
    return reduce(and_, map(set, paths))


def pair(paths):
    shared = compulsory(paths)
    return next((p, q) for p, q in combinations_with_replacement(paths, 2)
                if set(p).intersection(q) == shared)


def avoid(paths, blocked):
    return [p for p in paths if not set(p).intersection(blocked)]


def choose(paths):
    assert paths
    return paths[0]


def protected(paths, severe):
    """Avoid all initially avoidable severe arcs at once."""
    forbidden = severe - compulsory(paths)
    return choose(avoid(paths, forbidden))


def one(retract, route):
    return [(retract, route)] * 4


def fair(retract, pairs):
    assert len(pairs) == 2
    return [(retract, p) for p in pairs] * 2


class Plan:
    """Construct the first two attempts. Complete attempts begin at the source.
    An attempt after failure has a retreat to the source or a high vertex,
    and a new directed path. Retractions are represented in forward order.
    """

    def __init__(self, routes, h):
        self.h = h
        self.t = t = routes[0][-1][1]
        self.routes = routes
        self.edges = sorted(set().union(*routes))
        self.suffixes = {}
        self.lows = {}
        self.highs = {}
        self.child = None
        for p in routes:
            vs = vertices(p)
            portal = next(x for x in vs if x >= h)
            low, high = cut(p, portal)
            self.lows[p] = low
            self.highs[p] = high
            for k, v in enumerate(vs):
                suffix = p[k:]
                group = self.suffixes.setdefault(v, [])
                if suffix not in group:
                    group.append(suffix)
        if any(not self.highs[p] for p in routes):
            self.mode = "low-only"
            self.direct = next(p for p in routes if not self.highs[p])
            self.starts = [("low", 0, self.direct)] * 8
            self.compile()
            return
        strong = [v for v, tails in self.suffixes.items()
                  if h <= v < t and not compulsory(tails)]
        self.a = a = min(strong, default=t)
        pin = routes[0][-1]
        self.inside = []
        self.outside = []
        for p in routes:
            if (a == t and p[-1] == pin) or (a != t and a in vertices(p)):
                approach = cut(p, a)[0]
                if approach not in self.inside:
                    self.inside.append(approach)
            else:
                self.outside.append(p)
        entrance_set = {e for p in self.inside for e in p if e[0] >= h}
        assert entrance_set.isdisjoint({e for p in self.outside for e in p})
        if not self.outside:
            self.mode = "reduce"
            reduced = [p[:-1] for p in self.inside] if a == t else self.inside
            self.child = Plan(reduced, h)
            assert self.child.t < t and set(self.child.edges) <= set(self.edges)
            return
        self.tails = pair(self.suffixes[a]) if a < t else ((), ())
        assert not set(self.tails[0]).intersection(self.tails[1])
        # Pair up entrance high suffixes only, allowing arbitrary low overlap.
        entrance_highs = {p:tuple(e for e in p if e[0] >= h) for p in self.inside}
        selected = pair(list(entrance_highs.values()))
        self.arrivals = tuple(next(p for p, q in entrance_highs.items() if q == r)
                              for r in selected)
        self.outside_setup()
        self.starts = [("in", i, entrance + tail)
                       for entrance in self.arrivals
                       for i, tail in enumerate(self.tails)]
        self.starts.extend([("out", i, p) for i, p in self.selected.items()]
                           * (4 // len(self.selected)))
        self.compile()

    def outside_setup(self):
        tracks = set().union(*self.tails)
        clear = avoid(self.outside, tracks)
        self.selected = {}
        self.shared = {}
        if clear:
            self.selected[0] = choose(clear)
            self.shared[0] = ()
        else:
            for i, tail in enumerate(self.tails):
                for v in reversed(vertices(tail)):
                    new = [cut(p, v)[0] for p in self.outside
                           if v in vertices(p)
                           and not set(cut(p, v)[0]).intersection(tracks)]
                    if new:
                        self.shared[i] = cut(tail, v)[1]
                        self.selected[i] = new[0] + self.shared[i]
                        break
        assert self.selected
        if len(self.selected) == 1:
            self.mode = "single"
        else:
            def heads(i):
                p = self.selected[i]
                first = len(p) - len(self.shared[i])
                return set(v for v in vertices(p)[:first + 1] if v >= self.h)

            common = heads(0) & heads(1)
            if common:
                self.mode = "common"
                self.w = max(common)
                self.selected[1] = (cut(self.selected[0], self.w)[0]
                                    + cut(self.selected[1], self.w)[1])
                assert self.selected[1] in self.outside
                assert self.lows[self.selected[0]] == self.lows[self.selected[1]]
                assert not set(cut(self.selected[0], self.w)[1]).intersection(
                    cut(self.selected[1], self.w)[1])
            else:
                self.mode = "disjoint"
                assert not set(self.highs[self.selected[0]]).intersection(
                    self.highs[self.selected[1]])
        u = self.portal(next(iter(self.selected.values())))
        b = set().union(*(set(self.highs[p]) - set(self.shared[i])
                          for i, p in self.selected.items()))
        self.severe_b = compulsory(self.suffixes[u]) & b

    def portal(self, p):
        return self.lows[p][-1][1]

    def compile(self):
        assert len(self.starts) == 8
        self.recoveries = {}
        whole = compulsory(self.routes)
        for side, i, p in self.starts:
            assert p in self.routes
            for f in set(p) - whole:
                key = side, i, p, f
                if key not in self.recoveries:
                    rec = self.recovery(side, i, p, f)
                    assert len(rec) == 4
                    for back, new in rec:
                        assert f not in back and f not in new
                        current = f[0]
                        for x, y, _ in reversed(back):
                            assert y == current
                            current = x
                        for x, y, _ in new:
                            assert x == current
                            current = y
                        assert current == self.t
                    self.recoveries[key] = rec

    def recovery(self, side, i, p, f):
        pre = prefix(p, f)
        if f[0] < self.h:
            live = [(s, path) for s, _, path in self.starts if f not in path]
            options = avoid(self.routes, {f})
            diagnostics["policy-low-mass-" + str(8 - len(live))] += 1
            if len(live) == 2:
                u = self.portal(live[0][1])
                assert all(self.portal(path) == u for _, path in live)
                preferred = protected(options, compulsory(self.suffixes[u]))
                return one(pre, preferred)[:2] + fair(pre, pair(options))[:2]
            if len(live) == 4 and all(s == "in" for s, _ in live):
                return one(pre, choose(avoid(self.outside, {f}) or options))
            if (len(live) == 4 and self.mode in {"common", "single"}
                    and all(s == "out" for s, _ in live)):
                u = self.portal(live[0][1])
                return one(pre, protected(options, compulsory(self.suffixes[u])))
            return fair(pre, pair(options))
        if side == "in":
            if f in self.tails[i]:
                if self.mode == "disjoint" and f not in self.shared[i]:
                    diagnostics["inside-private-switch"] += 1
                    return one(pre, self.selected[i])
                return fair(prefix(self.tails[i], f),
                            pair(avoid(self.suffixes[self.a], {f})))
            portal = self.portal(p)
            clear = avoid(self.inside, {f})
            local = [cut(q, portal)[1] for q in clear if portal in vertices(q)]
            if local:
                return one(prefix(self.highs[p], f), local[0] + self.tails[0])
            if clear:
                return one(pre, choose(avoid(self.arrivals, {f}) or clear)
                           + self.tails[0])
            if self.mode == "disjoint":
                return fair(pre, list(self.selected.values()))
            return one(pre, protected(self.outside, self.severe_b))
        assert side == "out"
        if f in self.shared[i]:
            back = prefix(self.tails[i], f)
            jump = one(back, choose(avoid(self.suffixes[self.a], {f})))
            if self.mode == "common":
                other = cut(self.selected[1-i], self.w)[1]
                switch = one(cut(pre, self.w)[1], other)
                diagnostics["outside-common-switch"] += 1
                return switch[:2] + jump[:2]
            return jump
        portal = self.portal(p)
        local = avoid(self.suffixes[portal], {f})
        if local:
            return one(prefix(self.highs[p], f), local[0])
        if self.mode == "disjoint":
            return one(pre, self.selected[1-i])
        clear = avoid(self.outside, {f})
        if clear:
            return one(pre, clear[0])
        return fair(pre, [q + self.tails[0] for q in self.arrivals])

    def score(self, closed):
        """Return 32 times an integer upper bound on mean level decrease."""
        if self.child:
            primary = set(self.child.edges) & closed
            return self.child.score(primary) + 32 * len(closed - primary)
        costs = {}
        total = 0
        for side, i, p in self.starts:
            f = next((x for x in p if x in closed), None)
            if f is None:
                continue
            for back, route in self.recoveries[side, i, p, f]:
                blocked_back = next((x for x in reversed(back) if x in closed),
                                    None)
                if blocked_back is not None:
                    # Open return up the freshly reversed portion, then retrace
                    # the original approach. A new clear path is now known.
                    assert back[0][0] >= self.h and blocked_back not in p
                    diagnostics["blocked-fresh-reversal"] += 1
                    total += 3
                    continue
                if set(back) - set(p):
                    diagnostics["open-fresh-reversal"] += 1
                loss = 0 if not back else 1 if (f[0] < self.h
                                               or back[0][0] >= self.h) else 2
                g = next((x for x in route if x in closed), None)
                if g is not None:
                    assert len(closed) == 2
                    if g[0] not in costs:
                        costs[g[0]] = self.final_loss(g[0], closed)
                    loss += costs[g[0]]
                total += loss
        assert total <= 32 * len(closed), (self.mode, self.h, self.edges,
                                            closed, total, self.starts)
        return total

    def final_loss(self, v, closed):
        """Look for a monotone reverse path then a forward one to t."""
        possible = {v}
        for e in reversed(self.edges):
            if e not in closed and e[1] in possible:
                possible.add(e[0])
        for z in possible:
            if z >= self.h and avoid(self.suffixes[z], closed):
                return int(z != v)
        assert 0 in possible and avoid(self.routes, closed)
        return 1 if v < self.h else 2


def routes(n, edges):
    paths = [[] for _ in range(n)]
    paths[-1] = [()]
    for e in reversed(sorted(edges)):
        paths[e[0]].extend((e,) + p for p in paths[e[1]])
    return paths[0]


def check(edges, n, thresholds, shuffle=None):
    paths = routes(n, edges)
    if not paths:
        return
    assert len(paths) < 20000
    if shuffle is not None:
        shuffle.shuffle(paths)
    present = sorted(set().union(*paths))
    inputs = [set(f) for r in range(3) for f in combinations(present, r)
              if avoid(paths, f)]
    diagnostics["maps"] += 1
    for h in thresholds:
        try:
            policy = Plan(paths, h)
            diagnostics["plans-" + policy.mode] += 1
            for closed in inputs:
                diagnostics["worlds-" + str(len(closed))] += 1
                value = policy.score(closed)
                assert value <= 32 * len(closed)
                if closed and value == 32 * len(closed):
                    diagnostics["tight-worlds-" + str(len(closed))] += 1
        except Exception:
            print("failure on", n, h, edges, "paths", paths)
            raise


def exhaustive(n):
    """All simple topologically numbered DAGs with no off-path vertices."""
    for size in range(2, n+1):
        slots = list(combinations(range(size), 2))
        for mask in range(1 << len(slots)):
            if mask.bit_count() < size - 1:
                continue
            es = [(u, v, k) for k, (u, v) in enumerate(slots) if mask >> k & 1]
            if len({e[0] for e in es}) == len({e[1] for e in es}) == size-1:
                check(es, size, range(1, size))


def random_cases(count, seed):
    rng = Random(seed)
    for _ in range(count):
        size = rng.randrange(6, 13)
        es = []
        threshold = rng.randrange(1, size)
        for u, v in combinations(range(size), 2):
            if (u, v) == (0, size-1):
                continue
            if rng.random() < 2.9/size or v == u+1 and rng.random() < .45:
                es.append((u, v, len(es)))
                if rng.randrange(12) == 0:
                    es.append((u, v, len(es)))
        if not routes(size, es):
            es.extend([(0, threshold, len(es))])
            if threshold < size-1:
                es.append((threshold, size-1, len(es)))
        check(es, size, [threshold], rng)


def fixtures():
    # Two entrances, either disjoint outside approaches or a common fork,
    # unshared P portions, terminal portions and optional additional arcs.
    for common, detour, extra in product((False, True), repeat=3):
        es = [(0, 1), (1, 3), (0, 2), (2, 4), (1, 5), (2, 6),
              (3, 7), (4, 7), (7, 9), (7, 10), (9, 12), (10, 13),
              (12, 15), (13, 15)]
        if common:
            es += [(5, 8), (6, 8), (8, 12), (8, 13)]
        else:
            es += [(5, 12), (6, 13)]
        if detour:
            es += [(7, 11), (11, 14), (14, 15)]
        if extra:
            es += [(3, 4), (9, 10), (10, 12), (3, 7)]
        check([(u, v, k) for k, (u, v) in enumerate(es)], 16, [3])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, default=6, choices=range(1, 8))
    parser.add_argument("--random", type=int, default=2000)
    parser.add_argument("--seed", type=int, default=18933)
    options = parser.parse_args()
    fixtures()
    exhaustive(options.n)
    random_cases(options.random, options.seed)
    print(json.dumps({"parameters":vars(options), "counts":diagnostics},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()

