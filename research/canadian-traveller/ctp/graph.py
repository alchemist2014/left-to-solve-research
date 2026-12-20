"""Positive rational undirected multigraphs with immutable physical edge IDs."""
from fractions import Fraction
from heapq import heappop, heappush
from math import inf, lcm
from typing import NamedTuple


class Graph:
    """Vertices are 0,...,n-1. All internal lengths are in units of 1/scale."""

    __slots__ = ("n", "scale", "edges", "adj")

    def __init__(self, n, edges):
        if type(n) is not int or n < 1:
            raise ValueError("expected a positive integer vertex count")
        self.n = n
        raw = tuple(edges)
        scale = 1
        for u, v, w in raw:
            self.validate_vertex(u)
            self.validate_vertex(v)
            if type(w) not in (int, Fraction) or w <= 0:
                raise ValueError("lengths must be positive integers or Fractions")
            if type(w) is Fraction:
                scale = lcm(scale, w.denominator)
        self.scale = scale
        self.edges = tuple((u, v, w.numerator * (scale // w.denominator))
                           for u, v, w in raw)
        adj = [[] for _ in range(n)]
        for i, (u, v, w) in enumerate(self.edges):
            adj[u].append((v, w, i))
            if u != v:
                adj[v].append((u, w, i))
        self.adj = tuple(tuple(a) for a in adj)

    def validate_vertex(self, v):
        if type(v) is not int or not 0 <= v < self.n:
            raise ValueError("invalid vertex ID")

    def validate_edge(self, e):
        if type(e) is not int or not 0 <= e < len(self.edges):
            raise ValueError("invalid edge ID")

    def other(self, e, u):
        self.validate_edge(e)
        x, y, _ = self.edges[e]
        if x == u:
            return y
        if y == u:
            return x
        raise ValueError("edge is not incident to the traveller")


class Labels(NamedTuple):
    root: int
    dist: dict
    parent: dict

    def up(self, v):
        """List physical edges on the path from v to the label root."""
        if v not in self.dist:
            raise ValueError("missing distance label")
        path = []
        while v != self.root:
            v, e = self.parent[v]
            path.append(e)
        return path


def shortest(graph, root, known, *, cutoff=inf, deadlines=None, default=inf,
             stop=None, allowed=None, forbidden_steps=None):
    """Dijkstra with optional cumulative departure deadlines and arrival cutoff.

    Equal labels settle by vertex ID, with the first relaxation winning at a tie.
    If stop is set, only distances settled through that vertex are returned.
    A forbidden step is a pair (departure vertex, physical edge ID).
    """
    graph.validate_vertex(root)
    tentative = {root: 0}
    dist = {}
    parent = {}
    queue = [(0, root)]
    while queue:
        d, u = heappop(queue)
        if u in dist:
            continue
        dist[u] = d
        if u == stop:
            break
        if deadlines is not None and d > deadlines.get(u, default):
            continue
        for v, w, e in graph.adj[u]:
            if allowed is not None and e not in allowed:
                continue
            if forbidden_steps is not None and (u, e) in forbidden_steps:
                continue
            nd = d + w
            if e not in known and nd <= cutoff and nd < tentative.get(v, inf):
                tentative[v] = nd
                parent[v] = u, e
                heappush(queue, (nd, v))
    return Labels(root, dist, parent)
