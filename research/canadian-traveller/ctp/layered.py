"""Search reversible roads whose permitted forward directions form a DAG.

See paper/layers.tex. No paths are enumerated. Only recorded failures enter
the planning routines. The traveller ignores other disclosures.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import lcm
from random import SystemRandom
from types import MappingProxyType

from .graph import shortest
from .policy import Traveller


@dataclass(frozen=True)
class Plan:
    graph: object
    s: int
    t: int
    order: tuple
    arcs: tuple                   # (edge, tail), sorted by physical ID
    out: MappingProxyType         # vertex -> tuple of (edge, head)
    h: MappingProxyType           # frozen longest approach in integer units
    L: int


def _shortest_arcs(graph, s, t, known):
    ds = shortest(graph, s, known).dist
    if t not in ds:
        raise ValueError("no surviving route")
    dt = shortest(graph, t, known, cutoff=ds[t]).dist
    for u, d in ds.items():
        for v, w, e in graph.adj[u]:
            if e not in known and v in dt and d + w + dt[v] == ds[t]:
                yield e, u


def prepare(graph, s, t, *, arcs=None, known=()):
    """Freeze a public plan. Supply (edge, tail) pairs or use all shortest paths."""
    graph.validate_vertex(s)
    graph.validate_vertex(t)
    blocked = set()
    for e in known:
        graph.validate_edge(e)
        blocked.add(e)
    if arcs is None:
        arcs = _shortest_arcs(graph, s, t, blocked)
    out = {s: [], t: []}
    degree = {s: 0, t: 0}
    seen = set()
    for arc in arcs:
        try:
            e, u = arc
        except (TypeError, ValueError) as exc:
            raise ValueError("expected an (edge, tail) pair") from exc
        graph.validate_vertex(u)
        v = graph.other(e, u)
        if e in seen:
            raise ValueError("repeated physical edge")
        seen.add(e)
        out.setdefault(u, []).append((e, v))
        out.setdefault(v, [])
        degree.setdefault(u, 0)
        degree[v] = degree.get(v, 0) + 1

    # Check the entire orientation, even if a dead branch will be pruned.
    order = [v for v, d in degree.items() if not d]
    h = {s: 0}
    for u in order:
        for e, v in out[u]:
            if u in h and e not in blocked:
                h[v] = max(h.get(v, 0), h[u] + graph.edges[e][2])
            degree[v] -= 1
            if not degree[v]:
                order.append(v)
    if len(order) != len(out):
        raise ValueError("the supplied plan has a directed cycle")
    if t not in h:
        raise ValueError("the plan contains no route")

    keep = {t: ()}
    for u in reversed(order):
        if u in h and u != t:
            row = sorted((e, v) for e, v in out[u] if e not in blocked and v in keep)
            if row:
                keep[u] = tuple(row)
    arcs = tuple(sorted((e, u) for u, row in keep.items() for e, v in row))
    return Plan(graph, s, t, tuple(u for u in order if u in keep), arcs,
                MappingProxyType(keep), MappingProxyType({u: h[u] for u in keep}), h[t])


def _word(bitsource, width):
    value = bitsource.getrandbits(width)
    if type(value) is not int or not 0 <= value < 1 << width:
        raise ValueError("invalid random word")
    return value


@dataclass(frozen=True)
class Law:
    levels: tuple
    masses: tuple
    counts: tuple
    bits: int
    b: Fraction
    rounded_cap: Fraction

    def draw(self, bitsource, *, exact=False):
        if not self.levels:
            return Fraction(1)
        if exact:
            # Rejection takes fewer than two draws in expectation. Only
            # this optional mode can use an unbounded number of bits.
            D = lcm(*(x.denominator for x in self.masses))
            if D == 1:
                return self.levels[self.masses.index(1)]
            while (j := _word(bitsource, (D - 1).bit_length())) >= D:
                pass
            buckets = (int(p * D) for p in self.masses)
        else:
            j = _word(bitsource, self.bits)
            buckets = self.counts
        for x, n in zip(self.levels, buckets):
            if j < n:
                return x
            j -= n
        raise ValueError("invalid random word")


def thresholds(dag):
    """Compute both optimal rational masses and a bounded-bit implementation."""
    levels = tuple(sorted({Fraction(dag.h[u], dag.L) for _, u in dag.arcs if dag.h[u]}))
    if not levels:
        return Law((), (), (), 0, Fraction(0), Fraction(0))
    weights = [Fraction(0)] * len(levels)
    remaining = Fraction(1)
    for i in reversed(range(len(levels))):
        x = levels[i]
        step = x - (levels[i-1] if i else 0)
        weights[i] = min(remaining, 2 * step / x)
        remaining -= weights[i]
        if not remaining:
            b = x * (1 - weights[i] / 2)
            break
    bits = (16 * len(levels) - 1).bit_length()
    M = 1 << bits
    counts = []
    used = 0
    total = credit = cap = Fraction(0)
    for x, w in zip(levels, weights):
        total += w
        count = int(M * total) - used
        counts.append(count)
        used += count
        credit += x * count / (2 * M)
        cap = max(cap, x - credit)
    return Law(levels, tuple(weights), tuple(counts), bits, b, cap)


def certificate(dag, k, *, exact=False):
    """Upper bound in graph units given a survivor and at most k plan failures."""
    if type(k) is not int or k < 0:
        raise ValueError("expected a nonnegative integer budget")
    law = thresholds(dag)
    charge = {0: Fraction(0)}
    credit = Fraction(0)
    for x, w, n in zip(law.levels, law.masses, law.counts):
        credit += x * (w if exact else Fraction(n, 1 << law.bits)) / 2
        charge[x * dag.L] = x - credit
    prices = sorted((charge[dag.h[u]] for e, u in dag.arcs), reverse=True)
    return dag.L * (1 + 2 * sum(prices[:k]))


def _reachable(dag, sources, allowed, known):
    """Include heads reached by one last step out of the allowed tails."""
    seen = set(sources)
    for u in dag.order:
        if u in seen and u in allowed:
            seen.update(v for e, v in dag.out[u] if e not in known)
    return seen


def _towards(dag, port, allowed, known):
    """First available outgoing edge on the lexicographically first suffix."""
    step = {port: None}
    for u in reversed(dag.order):
        if u in allowed and u != port:
            for e, v in dag.out[u]:
                if v in step and e not in known:
                    step[u] = e, v
                    break
    return step


def _path(dag, source, port, allowed, known):
    step = _towards(dag, port, allowed, known)
    if source not in step:
        return None
    path = []
    while source != port:
        e, source = step[source]
        path.append(e)
    return path


@dataclass(frozen=True)
class _Suffix:
    order: tuple
    out: dict
    h: dict


@dataclass(frozen=True)
class _Access:
    plan: Plan
    low: set
    origin: dict


def corridor_ends(dag):
    """Height at the first fork or destination, starting at each vertex."""
    end = {}
    for v in reversed(dag.order):
        row = dag.out[v]
        end[v] = end[row[0][1]] if len(row) == 1 else dag.h[v]
    return end


def _promoted(dag, cut):
    end = corridor_ends(dag)
    real = {v for v in dag.order if v != dag.s and end[v] >= cut}
    low = set(dag.order) - real
    origin = {}
    out = {v: dag.out[v] for v in real}
    h = {v: dag.h[v] for v in real}
    for u in low:
        for e, v in dag.out[u]:
            if v in real:
                # Negative labels are formal copies. No fictitious movement.
                key = -1 - e
                origin[key] = u
                out[key] = ((e, v),)
                h[key] = dag.h[u]
    order = tuple(origin) + tuple(v for v in dag.order if v in real)
    return _Suffix(order, out, h), set(h), _Access(dag, low, origin)


def _choice(dag, vertices, port, access, known):
    """Return None, a direct portal, or (inside, outside, compulsory arc)."""
    reached = _reachable(access.plan, (access.plan.s,), access.low, known)
    offered = {v for v in vertices if access.origin.get(v) in reached}
    active = (_reachable(dag, offered, vertices, known)
              & _towards(dag, port, vertices, known).keys() & vertices)
    portals = offered & active
    if not portals:
        return None

    # Bit i stands for arc i in order of increasing (tail height, ID).
    # Intersect compulsory sets over the possible first steps.
    ranked = sorted((dag.h[u], e, u, v) for u in active for e, v in dag.out[u]
                    if e not in known and v in active)
    rank = {e: i for i, (_, e, _, _) in enumerate(ranked)}
    must = {port: 0}
    for u in reversed(dag.order):
        if u in active and u != port:
            common = -1
            for e, v in dag.out[u]:
                if e in rank:
                    common &= (1 << rank[e]) | must[v]
            if common < 0:
                raise AssertionError("pruned vertex lacks a continuation")
            must[u] = common
    direct = [v for v in portals if not must[v]]
    if direct:
        return min(direct)
    latest = min(must[v].bit_length() - 1 for v in portals)
    _, e, y, g = ranked[latest]
    inside = set(_towards(dag, y, active, known))
    return inside, active - inside, (e, y, g)


class LayeredTraveller(Traveller):
    """Directed forward attempts and a single physical stack of reversible steps."""

    def __init__(self, graph, s, t, attempt, *, bitsource=None, notes=None):
        super().__init__(graph, s, t, attempt, notes=notes)
        self.bits = SystemRandom() if bitsource is None else bitsource
        self.stack = []

    def _rewind(self, depth):
        while len(self.stack) > depth:
            e = self.stack.pop()
            if not self.attempt(e):
                raise ValueError("the state of a traversed edge changed")
            self.pos = self.graph.other(e, self.pos)

    def _advance(self, path, rewind_to):
        for e in path:
            if e in self.known:
                raise AssertionError("repeated failure")
            if not self.attempt(e):
                self.known.add(e)
                self._note("failure", self.pos, e)
                self._rewind(rewind_to)
                return False
            self.pos = self.graph.other(e, self.pos)
            self.stack.append(e)
        return True

    def _finish(self, dag, allowed, port):
        """Retry suffixes at a fixed high vertex, then return to s if exhausted."""
        depth = len(self.stack)
        while True:
            path = _path(dag, self.pos, port, allowed, self.known)
            if path is None:
                self._rewind(0)
                return False
            if self._advance(path, depth):
                return True

    def _frame(self, dag, vertices, port, access):
        """Yield child arguments. Local pruning never discards a parent suffix."""
        while True:
            choice = _choice(dag, vertices, port, access, self.known)
            if choice is None:
                return False
            if type(choice) is int:
                prefix = _path(access.plan, self.s, access.origin[choice], access.low, self.known)
                if self._advance(prefix, 0):
                    if choice == port or self._finish(dag, vertices, port):
                        return True
                del prefix
                continue
            pending = {0: choice[0], 1: choice[1]}
            e, y, g = choice[2]
            del choice, vertices
            first = _word(self.bits, 1)
            self._note("split", e, first)
            # Retain only an untried sibling across a recursive call. Every
            # available g-to-port path lies in the original outside graph.
            # It could have been appended to the approach through e at the
            # split, and no path can enter the inside from outside.
            for right in (first, 1 - first):
                if right:
                    if (yield pending.pop(1), port):
                        return True
                elif g in _towards(dag, port, dag.h, self.known):
                    if (yield pending.pop(0), y):
                        if self._advance([e], 0) and self._finish(dag, dag.h, port):
                            return True
            return False

    def phase(self, dag, p, *, corridors=False):
        """Try this plan once. Exhaustion returns to s with discoveries retained."""
        if self.graph is not dag.graph or (self.s, self.t) != (dag.s, dag.t):
            raise ValueError("the plan does not match the journey")
        if self.pos != self.s or self.stack:
            raise ValueError("a phase must begin at the source")
        if type(p) not in (int, Fraction) or not 0 < p <= 1:
            raise ValueError("expected a rational threshold in (0,1]")
        if self.s == self.t:
            return True
        self._note("phase", dag.L, p)
        cut = p * dag.L
        if corridors:
            view, high, access = _promoted(dag, cut)
        else:
            low = {v for v in dag.order if dag.h[v] < cut}
            high = set(dag.order) - low
            view = dag
            access = _Access(dag, low, {v: v for v in high})
        # Explicit continuations avoid a recursion limit on long chains.
        frames = [self._frame(view, high, self.t, access)]
        result = None
        while frames:
            try:
                subset, port = frames[-1].send(result)
            except StopIteration as done:
                frames.pop()
                result = done.value
            else:
                frames.append(self._frame(view, subset, port, access))
                result = None
        return result


def navigate(graph, s, t, attempt, *, arcs=None, exact=False, bitsource=None, notes=None):
    """Use an explicit plan once, or repeatedly rebuild the shortest-path DAG.

    The improved bound for one successful phase needs a surviving directed
    path in that plan. Earlier exhausted phases incur additional travel.
    """
    tr = LayeredTraveller(graph, s, t, attempt, notes=notes, bitsource=bitsource)
    if s == t:
        return
    while True:
        dag = prepare(graph, s, t, arcs=arcs, known=tr.known)
        if tr.phase(dag, thresholds(dag).draw(tr.bits, exact=exact)):
            return
        if arcs is not None:
            raise ValueError("no survivor in the supplied plan, promise failed")
