"""Physical-ID graph operations for selective return frames.

A frame can omit an edge even though it has never failed and the two endpoints
are close to the port. All searches are explicitly restricted to the frame.
"""

from dataclasses import dataclass, field
from fractions import Fraction
from typing import NamedTuple
from heapq import heappop, heappush
from math import inf

from .graph import shortest
from .select_rules import P, Q
from .support import Support


class _Restricted(Support):
    """Use the iterative bridge decomposition on exactly the chosen edges."""

    def __init__(self, graph, edges, port, radius):
        self.g, self.t, self.q = graph, port, radius
        self.edges = {e for e in edges if graph.edges[e][0] != graph.edges[e][1]}
        self.tin, self.end, self.block, self.bridges = {}, {}, {}, {}
        self._decompose()
        # The search above visits only the component of the port. In an
        # undirected graph one endpoint suffices to test membership.
        self.edges = {e for e in self.edges if graph.edges[e][0] in self.tin}


def support(graph, edges, port, radius):
    """Decompose a component. Use radius_edges first for radius pruning."""
    return _Restricted(graph, edges, port, radius)


def radius_edges(graph, edges, port, radius, known):
    """Every retained physical edge occurs on a short walk to the port."""
    labels = shortest(graph, port, known, cutoff=radius, allowed=edges)
    return {
        e
        for u, d in labels.dist.items()
        for v, w, e in graph.adj[u]
        if v != u and d + w <= radius and e in edges and e not in known
    }


def _nearest(graph, edges, entries, radius):
    """Multi-source distances in a graph with recorded failures removed."""
    dist = {}
    heap = []
    for u in entries:
        dist[u] = 0
        heappush(heap, (0, u))
    while heap:
        d, u = heappop(heap)
        if d != dist[u]:
            continue
        for v, w, e in graph.adj[u]:
            nd = d + w
            if e in edges and nd <= radius and nd < dist.get(v, inf):
                dist[v] = nd
                heappush(heap, (nd, v))
    return dist


def prune(graph, edges, port, radius, limit, entries, known):
    """Keep entry walks within radius and port loops within limit (both in J)."""
    active = radius_edges(graph, edges, port, radius, known)
    depths = shortest(graph, port, (), allowed=active).dist
    near = _nearest(graph, active, entries, radius)
    kept = set()
    for e in active:
        u, v, w = graph.edges[e]
        if (
            depths[u] + w + depths[v] <= limit
            or (u in near and near[u] + w + depths[v] <= radius)
            or (v in near and near[v] + w + depths[u] <= radius)
        ):
            kept.add(e)
    return kept


def targets(graph, edges, gate, port, radius):
    """Endpoints and compulsory tails in a newly frozen ordinary block."""
    result = {gate, port}
    path = shortest(graph, port, (), stop=gate, cutoff=radius, allowed=edges).up(gate)
    v = gate
    for e in path:
        if (
            gate
            not in shortest(
                graph, port, {e}, allowed=edges, cutoff=radius, stop=gate
            ).dist
        ):
            result.add(v)
        v = graph.other(e, v)
    return result


def root_edges(j):
    """All physical edges internal to the root block."""
    return frozenset(
        e for e in j.edges if all(j.block[v] == j.t for v in j.g.edges[e][:2])
    )


def danger_threshold(rules, cap, d):
    """Avoidance distances strictly above this trigger the witness test."""
    return max(rules.T * cap + d, 2 * Q * cap - ((1 - rules.H) * cap - d) / rules.M_H)


def witness(j, direct, eligible, rules, cap):
    """Return a direct entry or child edge admitting all dangerous avoidances.

    Follow a shortest tree toward the port. A dangerous edge would be the
    parent of its unaided tail. At that tail the two-radii bound can sometimes
    exclude danger even before recomputing any avoiding distance.
    """
    choices = []
    for e, root in sorted(j.bridges.items()):
        gate = j.gate(e)
        if j.block[gate] == j.t and any(j.below(root, x) for x in eligible):
            choices.append(("child", e, gate))
    choices.extend(("direct", x, x) for x in sorted(direct))
    ids = root_edges(j)
    labels = shortest(j.g, j.t, (), allowed=ids)
    for y, (_, e) in labels.parent.items():
        d = labels.dist[y]
        threshold = danger_threshold(rules, cap, d)
        if 2 * j.q - d <= threshold:
            continue
        alt = shortest(j.g, j.t, {e}, allowed=ids).dist
        if alt[y] > threshold:
            choices = [obj for obj in choices if alt[obj[2]] <= j.q]
    if not choices:
        raise AssertionError("no surviving root object")
    return choices[0][:2]


@dataclass(eq=False)
class Block:
    """The parent is a specific frame, never an index. Each set is frozen."""

    kind: str
    parent: "Frame"
    gate: int
    port: int
    ids: frozenset
    D0: int
    R: Fraction
    W: Fraction | None
    edge: int | None = None
    goals: frozenset = frozenset()
    high: bool = False
    settled: bool = False


@dataclass(eq=False)
class Frame:
    port: int
    ids: frozenset
    exterior: frozenset = frozenset()
    attachment: Block | None = None
    limits: dict = field(default_factory=dict)


class Selection(NamedTuple):
    root: Block
    certificate: tuple
    head: object


class Candidate(NamedTuple):
    frame: Frame | None
    kept: frozenset
    splits: tuple
    removed: frozenset


class Frames:
    """One phase's active domains, reservations and return thresholds."""

    def __init__(self, graph, s, t, known, rules, cap, rng, note):
        self.g, self.s, self.t, self.known = graph, s, t, known
        self.rules, self.cap, self.rng, self.note = rules, cap, rng, note
        self.q = Q * cap
        initial = radius_edges(graph, range(len(graph.edges)), t, self.q, known)
        self.stack = [Frame(t, frozenset(initial))]

    def attachments(self):
        """Route order, from the innermost domain toward t."""
        return [f.attachment for f in reversed(self.stack) if f.attachment is not None]

    def thresholds(self):
        limits = {}
        for frame in self.stack:
            for e, limit in frame.limits.items():
                limits[e] = min(limits.get(e, inf), limit)
        return limits

    def normalize(self):
        """Pop through empty domains. Never restore an edge within a frame."""
        head = shortest(self.g, self.s, self.known, cutoff=P * self.cap)
        while self.stack:
            f = self.stack[-1]
            outside = shortest(
                self.g,
                self.t,
                self.known,
                allowed=f.exterior,
                cutoff=self.q,
                stop=f.port,
            ).dist.get(f.port, inf)
            if outside <= self.q:
                active = support(self.g, f.ids - self.known, f.port, self.q - outside)
                f.ids = frozenset(active.edges)
                dist = shortest(self.g, f.port, (), cutoff=active.q, allowed=f.ids).dist
                certs = {}
                for x, d in dist.items():
                    if x == self.s:
                        certs[x] = (0, None, self.s)
                        continue
                    for u, w, e in self.g.adj[x]:
                        if u == x or u not in head.dist or e in self.known:
                            continue
                        key = (head.dist[u] + w, e, u)
                        if key[0] + d + outside <= self.cap and (
                            x not in certs or key < certs[x]
                        ):
                            certs[x] = key
                if certs:
                    return head, outside, dist, certs
            self.stack.pop()
            self.note("pop", f.port, len(self.stack))
        return None

    def select(self):
        """A restart may descend through many blocks without taking a step."""
        high = self.rules.H * self.cap
        while (live := self.normalize()) is not None:
            head, outside, dist, certs = live
            f = self.stack[-1]
            radius = self.q - outside
            f.ids = frozenset(
                prune(
                    self.g,
                    f.ids,
                    f.port,
                    radius,
                    self.rules.T * self.cap,
                    certs,
                    self.known,
                )
            )
            j = support(self.g, f.ids, f.port, radius)
            direct = {
                x: cert[0] + dist[x] + outside
                for x, cert in certs.items()
                if j.block[x] == f.port
            }
            price = min(direct.values(), default=inf)
            if price <= high:
                x = min(x for x in direct if direct[x] == price)
            else:
                kind, x = witness(j, direct, certs, self.rules, self.cap)
                if kind == "child":
                    both = any(not j.below(j.bridges[x], v) for v in certs)
                    if both:
                        self.note("draw", "ordinary")
                    inner = (
                        not both or self.rng.getrandbits(24) < self.rules.split_count
                    )
                    self.note("split", x, both, inner)
                    self._push(x, inner, "ordinary", outside, self.rules.H)
                    continue
            stored = None
            if price >= self.rules.lam * self.cap:
                stored = Fraction(min(price, high), self.cap)
            start = Block(
                "direct",
                f,
                x,
                f.port,
                root_edges(j),
                outside,
                radius,
                stored,
                high=price > high,
            )
            self.note("entry", x, price, stored)
            return Selection(start, certs[x], head)
        return None

    def _push(self, e, inner, kind, D0, W):
        f = self.stack[-1]
        radius = self.q - D0
        j = support(self.g, f.ids, f.port, radius)
        side = frozenset(h for h in f.ids if j.internal(e, h))
        if inner:
            gate = j.gate(e)
            if j.block[gate] != f.port:
                raise AssertionError("upstream choice is not immediate")
            ids = root_edges(j)
            goals = frozenset(
                targets(self.g, ids, gate, f.port, radius) if kind == "ordinary" else ()
            )
            block = Block(kind, f, gate, f.port, ids, D0, radius, W, e, goals)
            self.stack.append(Frame(j.bridges[e], side, f.exterior | ids | {e}, block))
            self.note("push", kind, e, D0, radius, W)
        else:
            self.stack.append(Frame(f.port, f.ids - side - {e}, f.exterior))
            self.note("exclude", kind, e)

    def candidate(self, block, path, updated):
        """Freeze the list and actual losses before seeing any order bits."""
        self.normalize()
        if block.parent not in self.stack or not (self.stack[-1].ids & block.ids):
            return Candidate(None, frozenset(), (), frozenset())
        f = self.stack[-1]
        edited = (f.ids - block.ids) | (f.ids & updated.edges)
        part = support(self.g, edited, f.port, block.R)
        splits = tuple(e for e in path if e in updated.bridges and e in part.edges)
        for e in splits:
            if part.bridges.get(e) != updated.bridges[e]:
                raise AssertionError("a splitting edge lost its orientation")
        lost = frozenset(path) & (f.ids - part.edges)
        return Candidate(f, frozenset(part.edges), splits, lost)

    def _limit(self, edge, threshold):
        f = self.stack[-1]
        f.limits[edge] = min(threshold, f.limits.get(edge, inf))
        self.note("limit", edge, threshold)

    def order(self, block, path, updated, number):
        proposal = self.candidate(block, path, updated)
        inner, take = self.rules.bins(block.W)
        self.note("draw", "order", block.W)
        draw = self.rng.getrandbits(32)
        result = "inner" if draw < inner else "force" if draw < take else "outer"
        self.note("order", number, proposal.splits, result, block.W)
        if result == "force" or proposal.frame is None:
            return result
        proposal.frame.ids = proposal.kept
        if result == "inner":
            dist = shortest(self.g, block.port, (), allowed=updated.edges).dist
            for e in reversed(proposal.splits):
                D0 = block.D0 + dist[self.stack[-1].port]
                self._push(e, True, "chain", D0, block.W)
        else:
            limits = {}
            if self.rules.enabled:
                first = sum(self.g.edges[e][2] for e in path) + block.D0
                price = (
                    first if number == 1 else 2 * self.q
                ) + self.rules.reserve * self.cap
                for e in path:
                    limits[e] = price
                    if e in proposal.removed:
                        self._limit(e, price)
                    price -= self.g.edges[e][2]
            for e in proposal.splits:
                self._push(e, False, "chain", block.D0, block.W)
                if self.rules.enabled:
                    self._limit(e, limits[e])
        return result
