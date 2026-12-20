"""Online bridge-reservation strategy for the Canadian Traveller Problem.

All labels, plans and choices depend on the graph, the processed observations,
the public budget (if any) and private bits. An edge can be tested only at the
traveller's current endpoint. The hidden set and the true optimum are absent.
"""
from fractions import Fraction
from random import SystemRandom

from .graph import shortest
from .schedule import grid, shift
from .support import Support

RATIO = Fraction(4, 3)


def grid_bits(graph, k):
    """Bit precision for either the known-budget or the parameter-free variant."""
    m = len(graph.edges)
    cells = 128 * (max(1, m) if k is None else max(1, k) * (2*m + graph.n))
    return (cells - 1).bit_length()


def entries(graph, head, tail, known, limit):
    """Find a cheapest admissible certificate (u,x) for each eligible x.

    head and tail are truncated at 3L/4 and L/4, respectively. Equal prefix
    lengths prefer the smaller physical edge ID.
    """
    result = {}
    for x, after in tail.dist.items():
        for u, w, e in graph.adj[x]:
            if e in known or u not in head.dist:
                continue
            key = head.dist[u] + w, e, u
            if key[0] + after <= limit and (x not in result or key < result[x]):
                result[x] = key
    return result


def plan(graph, x, cert, head, tail, support):
    """Return the (possibly shortened) prefix and remaining shortest suffix."""
    suffix = tail.up(x)
    v = x
    last = None
    for i, e in enumerate(suffix):
        w = graph.other(e, v)
        if e in support.bridges:
            if v in head.dist:
                last = v, i
            if w in head.dist:
                last = w, i+1
        v = w
    if last is not None:
        y, index = last
        return head.up(y)[::-1], suffix[index:]
    _, e, u = cert
    return head.up(u)[::-1] + [e], suffix


class _Arrived(Exception):
    """Stop immediately on first reaching t, even inside a prefix."""


class BridgeTraveller:
    """State carried across phases. The walk stack is reset on each return."""

    def __init__(self, graph, s, t, attempt, *, k=None, bitsource=None, notes=None):
        graph.validate_vertex(s)
        graph.validate_vertex(t)
        if k is not None and (type(k) is not int or k < 0):
            raise ValueError("k must be a nonnegative integer")
        self.k = None if k is None else min(k, len(graph.edges))
        self.g = graph
        self.pos = self.s = s
        self.t = t
        self.attempt = attempt
        self.rng = SystemRandom() if bitsource is None else bitsource
        self.notes = notes
        self.known = set()
        self.steps = []
        self.anchor = 0

    def note(self, *item):
        if self.notes is not None:
            self.notes.append(item)

    def _advance(self, path, stage, support=None):
        """Advance until failure. Keep the stop vertex for an immediate detour."""
        for e in path:
            if e in self.known:
                raise AssertionError("plan repeats a recorded failure")
            v = self.g.other(e, self.pos)
            if not self.attempt(e):
                self.known.add(e)
                self.note("blocked", stage, e, self.pos)
                if self.k is not None and len(self.known) > self.k:
                    raise ValueError("blockage count exceeds the advertised bound")
                return e
            self.steps.append(e)
            self.pos = v
            if v == self.t:
                raise _Arrived
            if support is not None and e in support.bridges:
                if v != support.gate(e):
                    raise AssertionError("upstream crossing on a forward tail")
                self.anchor = len(self.steps)
                self.note("gate", e, v)
        return None

    def _rewind(self, depth):
        if not 0 <= depth <= len(self.steps):
            raise AssertionError("invalid anchor depth")
        while len(self.steps) > depth:
            e = self.steps.pop()
            if not self.attempt(e):
                raise ValueError("the state of a traversed edge changed")
            self.pos = self.g.other(e, self.pos)

    def _trip(self, x, prefix, suffix, j):
        # The support j remains frozen on the entire trip.
        e = self._advance(prefix, "prefix")
        if e is not None:
            if j.prefix_trial(e, x):
                self._advance(j.detour(self.pos, e), "prefix-pair")
            return
        self.anchor = len(self.steps)
        e = self._advance(suffix, "primary", j)
        if e in j.bridges:
            self.note("primary-bridge", e)
            return
        self._advance(j.detour(self.pos, e), "forced", j)
        while True:
            self._rewind(self.anchor)
            tail = shortest(self.g, self.t, self.known, cutoff=j.q, stop=self.pos)
            if self.pos not in tail.dist:
                return
            self._advance(tail.up(self.pos), "local", j)

    def phase(self, cap):
        """Return True at the target or False at s when no eligible entry remains."""
        if type(cap) not in (int, Fraction) or cap <= 0:
            raise ValueError("expected a positive rational cap")
        if self.pos != self.s or self.steps:
            raise ValueError("start a phase at the source")
        if self.s == self.t:
            return True
        q, before, limit = cap//4, 3*cap//4, cap//1
        stack = []
        self.note("phase", cap)
        try:
            while True:
                if self.k is not None and len(self.known) == self.k:
                    d = shortest(self.g, self.t, self.known, cutoff=limit, stop=self.s)
                    if self.s not in d.dist:
                        break
                    self._advance(d.up(self.s), "complete")
                    raise AssertionError("open route missed the target")
                tail = shortest(self.g, self.t, self.known, cutoff=q)
                head = shortest(self.g, self.s, self.known, cutoff=before)
                certs = entries(self.g, head, tail, self.known, limit)
                if not certs:
                    break
                j = Support(self.g, tail, self.known, q)
                x = j.path_options(certs, stack, self.rng, self.notes)
                prefix, suffix = plan(self.g, x, certs[x], head, tail, j)
                self.note("entry", x, tuple(stack))
                self._trip(x, prefix, suffix, j)
                self._rewind(0)
                self.note("restart", len(self.known))
        except _Arrived:
            self.note("reached", self.t)
            return True
        self.note("exhausted", self.s)
        return False


def navigate(graph, s, t, attempt, *, k=None, bitsource=None, notes=None):
    """Run the strategy. Supply an upper bound k or omit it to work without one."""
    tr = BridgeTraveller(graph, s, t, attempt, k=k, bitsource=bitsource, notes=notes)
    if s == t:
        return
    bits = grid_bits(graph, tr.k)
    first = None
    while True:
        labels = shortest(graph, t, tr.known, stop=s)
        if s not in labels.dist:
            raise ValueError("no surviving route")
        d = labels.dist[s]
        if tr.k is not None and tr.k == len(tr.known):
            # Equivalent to omitting exhausted empty phases.
            if not tr.phase(d):
                raise AssertionError("known open path failed")
            return
        if first is None:
            first = d * shift(tr.rng.getrandbits(bits), bits, RATIO)
        cap = grid(first, d, RATIO)
        if tr.phase(cap):
            return
        first = cap * RATIO
