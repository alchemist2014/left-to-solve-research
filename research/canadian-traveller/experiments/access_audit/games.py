"""Finite lower-bound examples for the price of asking questions in advance."""

from dataclasses import dataclass
from functools import cache
from itertools import combinations
from math import comb
import json

from experiments.shared_audit.reference import require


class Digraph:
    def __init__(self, limit):
        self.arcs = []
        self.graph = [[]]
        self.limit = limit
        self.sensitive = []

    def node(self):
        self.graph.append([])
        return len(self.graph) - 1

    def add(self, x, y, ordinary=True):
        e = len(self.arcs)
        self.arcs.append((x, y))
        self.graph[x].append((y, e))
        if ordinary:
            self.sensitive.append(e)
        return e

    def route(self, x, y):
        for _ in range(self.limit + 1):
            z = self.node()
            self.add(x, z, False)
            self.add(z, y, False)

    def close(self, sources):
        for source in sources:
            self.route(0, source)
        require(
            len(set(self.arcs)) == len(self.arcs) and all(x != y for x, y in self.arcs),
            "parallel arc or loop",
        )

    def lost(self, sources, world):
        """Independent DFS on the actual directed arcs, for every origin."""
        sites = set(sources) | {0}
        failed = set()
        for s in sites:
            reached = {s}
            stack = [s]
            while stack:
                u = stack.pop()
                for v, e in self.graph[u]:
                    if v not in reached and e not in world:
                        stack.append(v)
                        reached.add(v)
            if 0 not in reached:
                require(sites & reached == {s}, "unintended access to another source")
                failed.add(s)
            else:
                require(sites <= reached, "missing site after reaching root")
        return frozenset(failed)


@dataclass
class Branch:
    top: int
    tests: list
    children: list
    sources: list

    def inspect(self, world):
        for i, e in enumerate(self.tests):
            if e in world:
                lost = {self.top}
                for sibling in self.children[i + 1 :]:
                    lost.update(sibling.sources)
                if i < len(self.children):
                    other, extra = self.children[i].inspect(world)
                    return lost | other, i + 1 + extra
                return lost, i + 1
        return set(), len(self.tests)


def _build(net, b, k, exit_node):
    line = [exit_node] + [net.node() for _ in range(b)]
    tests = [net.add(line[i], line[i - 1]) for i in range(1, b + 1)]
    part = Branch(line[-1], tests, [], [line[-1]])
    if k > 1:
        for i in range(1, b):
            child = _build(net, b - i, k - 1, line[i - 1])
            for source in child.sources:
                net.route(source, line[i])
            part.children.append(child)
            part.sources.extend(child.sources)
    return part


def _worlds(items, k):
    for j in range(k + 1):
        yield from map(frozenset, combinations(items, j))


def examine(b, k, *, raw=False):
    """Verify decisions and all pivotal positions.

    raw=True expands the closure universe to include the redundant paths.
    Otherwise all such paths stay intact, even in the DFS calculation.
    """
    require(type(b) is int and type(k) is int and min(b, k) >= 1, "positive sizes required")
    net = Digraph(k)
    root = _build(net, b, k, 0)
    net.close(root.sources)
    tests = 0
    table = {}
    pivotal = set()
    for world in _worlds(range(len(net.arcs)) if raw else net.sensitive, k):
        answer = net.lost(root.sources, world)
        got, count = root.inspect(world)
        require(got == answer, "branch misclassification")
        tests = max(tests, count)
        for e in world:
            if table[world - {e}] != answer:
                pivotal.add(e)
        table[world] = answer
    expect = sum(comb(b, j) for j in range(1, min(b, k) + 1))
    require(
        tests == b and set(net.sensitive) == pivotal and len(pivotal) == expect,
        "unmatched decision or relevance count",
    )
    return dict(
        limit=k,
        queries=tests,
        sites=1 + len(root.sources),
        vertices=len(net.graph),
        arcs=len(net.arcs),
        essential=len(pivotal),
        raw=raw,
        worlds=len(table),
    )


def _depth(size, classes):
    """Direct optimal decision tree for the remaining undetermined positions."""
    masks = [sum(1 << i for i, w in enumerate(classes) if e in w) for e in range(size)]
    groups = {}
    for i, label in enumerate(classes.values()):
        groups[label] = groups.get(label, 0) | (1 << i)
    group = [groups[z] for z in classes.values()]

    @cache
    def solve(known):
        if not known & ~group[(known & -known).bit_length() - 1]:
            return 0
        ways = {known & mask for mask in masks} - {known, 0}
        return 1 + min(max(solve(side), solve(known ^ side)) for side in ways)

    return solve((1 << len(classes)) - 1)


def cover_case(n, edges):
    """Realize graph collision as terminal losses, with n padding edges."""
    require(
        type(n) is int
        and n >= 2
        and all(type(x) is int and type(y) is int and 0 <= x < y < n for x, y in edges)
        and len(set(edges)) == len(edges)
        and set().union(*map(set, edges)) == set(range(n)),
        "invalid graph",
    )
    v = set(range(n))
    cover = min(
        i
        for i in range(n + 1)
        if any(all(x in p or y in p for x, y in edges) for p in combinations(v, i))
    )
    net = Digraph(2)
    ports = [(net.node(), net.node()) for _ in range(3 * n)]
    for x, y in ports:
        net.add(x, y)
    for _, y in ports:
        net.route(y, 0)
    starts = {}
    for x, y in list(edges) + [(n + 2 * i, n + 2 * i + 1) for i in range(n)]:
        s = net.node()
        starts[frozenset([x, y])] = s
        for i in (x, y):
            net.route(s, ports[i][0])
    net.close(starts.values())
    worlds = {}
    for failed in _worlds(net.sensitive, 2):
        lost = net.lost(starts.values(), failed)
        expected = {starts[failed]} if failed in starts else set()
        require(lost == expected, "unintended loss pattern")
        worlds[failed] = lost
    depth = _depth(3 * n, worlds)
    require(depth == cover + n + 1, "vertex cover gap")
    return dict(n=n, edges=edges, cover=cover, adaptive=depth, worlds=len(worlds))


def run():
    raw = [examine(b, k, raw=True) for b, k in [(1, 1), (3, 1), (2, 2), (3, 2), (4, 2), (3, 3)]]
    regular = [examine(b, k) for b, k in [(3, 4), (5, 2), (5, 3), (6, 3), (4, 4), (5, 4)]]
    reductions = []
    for n in range(2, 5):
        edges = list(combinations(range(n), 2))
        for mask in range(1, 1 << len(edges)):
            selected = [e for i, e in enumerate(edges) if mask & (1 << i)]
            if set().union(*map(set, selected)) == set(range(n)):
                reductions.append(cover_case(n, selected))
    return dict(raw=raw, ordinary=regular, reductions=reductions)


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True, indent=2))
