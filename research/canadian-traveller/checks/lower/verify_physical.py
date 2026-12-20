"""Exact Bayesian CTP by full local observations on the eleven-vertex graph.

Python 3.11+ standard library, no external files. All costs and weights
are integers. The unrestricted solver has neither arm choices nor any
requirement to complete or reverse a particular excursion. It uses every
guaranteed-open physical edge and accounts for both endpoint observations.
"""
from __future__ import annotations

from collections import defaultdict
from fractions import Fraction
from functools import cache
from heapq import heapify, heappop, heappush
from itertools import permutations
import json

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def graph(short):
    source, target = "s", "t"
    edges = {}
    for i in range(3):
        hub = f"y{i}"
        for arm, length in (("c", 300000), ("d", 310000)):
            vertex = f"x{i}{arm}"
            edges["arm", i, arm] = source, vertex, length
            edges["leaf", i, arm] = vertex, hub, short
        edges["trunk", i] = hub, target, short
    worlds = {}
    for i in range(3):
        for arm, weight in (("c", 64), ("d", 59)):
            blocked = {("trunk", j) for j in range(3) if j != i}
            blocked.add(("leaf", i, arm))
            worlds[frozenset(blocked)] = weight
    for i, j in permutations(range(3), 2):
        blocked = {("trunk", i), ("leaf", j, "c"), ("leaf", j, "d")}
        worlds[frozenset(blocked)] = 59
    return source, target, edges, worlds


def solve(source, target, edges, worlds, *, failures=3):
    adj = defaultdict(dict)
    for e, (u, v, w) in edges.items():
        assert u != v and w >= 0
        adj[u][e] = v, w
        adj[v][e] = u, w
    assert source in adj and target in adj and len(worlds) >= 1
    assert all(len(f) == failures and f <= edges.keys() for f in worlds)

    @cache
    def values(posterior):
        """Map vertices to optimal costs before local revelation.

        Split worlds at any informative current vertex. Between informative
        observations nothing changes, so multi-source Dijkstra gives exactly
        the cost of reaching the best next informative vertex or destination.
        Each continuation value is an unnormalized sum over its worlds.
        """
        total_weight = sum(worlds[f] for f in posterior)
        costs = {target: 0}
        for v in adj:
            if v == target:
                continue
            parts = defaultdict(set)
            for f in posterior:
                signature = f.intersection(adj[v])
                parts[signature].add(f)
            if len(parts) > 1:
                costs[v] = sum(values(frozenset(b))[v] for b in parts.values())
        possible_blocks = frozenset.union(*posterior)
        heap = [(d, v) for v, d in costs.items()]
        heapify(heap)
        while heap:
            d, v = heappop(heap)
            if costs[v] != d:
                continue
            for e, (u, length) in adj[v].items():
                if e in possible_blocks:
                    continue
                new_cost = d + total_weight * length
                if u not in costs or new_cost < costs[u]:
                    costs[u] = new_cost
                    heappush(heap, (new_cost, u))
        return costs

    informed = sum(values(frozenset([f]))[source] for f in worlds)
    online = values(frozenset(worlds))[source]
    return online, informed, values.cache_info().currsize


def main():
    results = {}
    for short in (0, 1):
        problem = graph(short)
        assert len(problem[2]) == 15 and len(problem[3]) == 12
        online, informed, states = solve(*problem)
        ratio = Fraction(online, informed)
        assert informed == 218820000 + 1446 * short
        if short == 0:
            assert online == 875740000
            assert ratio == 4 + Fraction(23, 10941)
        else:
            assert ratio > Fraction(4002, 1000)
        results[f"short-link-{short}"] = dict(
            posterior_count=states, weighted_online=online,
            weighted_informed=informed, ratio=str(ratio), decimal=float(ratio))
    print(json.dumps(results, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()

