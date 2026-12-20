"""Expected travel on undirected maps with static hidden closures.

Only attempt(edge) can reveal a status. navigate uses no count bound.
navigate_budgeted uses k to choose the mixture and the last-closure policy.
See paper/oriented.tex for the charging argument.
"""
from fractions import Fraction
from math import inf
from typing import NamedTuple

from .graph import shortest
from .ordered import (C, U, P, RATIO, ORDER_BITS, ORDER_COUNT, OrderedTraveller,
                      Reservations, restart_or_single)
from .schedule import grid, shift


GRID_BITS = 29
POLICY_BITS = 18
RESTART_COUNT = 37361
ENABLE_COUNT = 223023
PUBLIC_RESTART = 56259
PUBLIC_ENABLE = 183501
SPLIT_COUNT = 599186
CHAIN_COUNT = 466034
GAMMA = C/P
ALPHA = Fraction(5, 12)
Z = Fraction(35, 36)


def _inside(j, block):
    """All physical edges of one block of the saved support."""
    return frozenset(e for e in j.edges
                     if all(j.block[v] == block for v in j.g.edges[e][:2]))


class Detail(NamedTuple):
    port: int | None
    internal: frozenset
    skipped: frozenset


class OrientedReservations(Reservations):
    """Store physical edges at birth, including those later lost from support."""

    def __init__(self, cap):
        super().__init__(cap)
        self.details = []

    def resume(self, support, certs):
        domain = super().resume(support, certs)
        del self.details[len(self.records):]
        return domain

    def _descent(self, j, common):
        # Keep every intermediate attachment, even on a deterministic descent.
        return min(common, key=lambda a: j.tin[j.bridges[a]])

    def _split(self, rng, note):
        note("order-draw", "split")
        return rng.getrandbits(ORDER_BITS) < SPLIT_COUNT

    def reserve(self, j, domain, edge, inner, gap=0, *, proposal=()):
        kept = super().reserve(j, domain, edge, inner, gap)
        if inner:
            port = j.block[j.gate(edge)]
            detail = Detail(port, _inside(j, port), frozenset())
        else:
            denied = frozenset(e for e in proposal
                               if e == edge or (e in j.edges and j.internal(edge, e)))
            detail = Detail(None, frozenset(), denied)
        self.details.append(detail)
        return kept

    def intact(self, h, known):
        """The current failure h has just been added to known."""
        found = [d for d in self.details if h in d.internal and d.internal & known == {h}]
        if len(found) > 1:
            raise AssertionError("overlapping active attachments")
        return found[0] if found else None

    def forbidden(self, graph, head):
        """Filter source-oriented steps, using fresh, unrestricted source labels."""
        return {(v, e) for d in self.details for e in d.skipped
                for v in graph.edges[e][:2] if v not in head.dist}


class OrientedTraveller(OrderedTraveller):
    """Every phase starts at s with a fresh coin and an empty reservation stack."""

    def __init__(self, graph, s, t, attempt, *, bitsource=None, notes=None, budgeted=False):
        super().__init__(graph, s, t, attempt, bitsource=bitsource, notes=notes)
        self.enable_count = PUBLIC_ENABLE if budgeted else ENABLE_COUNT

    def _begin_phase(self, cap):
        self.domains = OrientedReservations(self.cap)
        self.note("phase", cap)
        self.enabled = self.rng.getrandbits(POLICY_BITS) < self.enable_count
        self.note("returns", self.enabled)

    def _take_proposal(self, updated, domain, chain, tail, certs, path, number):
        self.note("order-draw", "chain")
        draw = self.rng.getrandbits(ORDER_BITS)
        if draw < CHAIN_COUNT:
            outcome = "inner"
            self.domains.order(updated, domain, chain, True, tail, certs)
        elif draw < ORDER_COUNT:
            outcome = "neutral"
        else:
            outcome = "outer"
            for e in chain:
                domain = self.domains.reserve(updated, domain, e, False, proposal=path)
        self.note("chain", number, tuple(chain), outcome)
        return outcome != "outer"

    def _prefix(self, x, j, h):
        if not j.prefix_trial(h, x):
            return
        block = j.block[self.pos]
        start = (self.pos, len(self.steps))
        self._advance(j.detour(self.pos, h), "prefix-2", self.gates)
        if self._retry() or j.block[x] == block:
            return
        marks = [start, (self.pos, len(self.steps))]
        self._gate_search(x, j, block, marks, self._length(start[1]))

    def _gate_search(self, x, j, block, marks, distance):
        """Search from stacked occurrences toward the child gate or destination."""
        residual = max(0, distance + (U-ALPHA)*self.cap)
        self.note("residual", 0, residual)
        if not residual:
            return
        gate, = (j.gate(b) for b, v in j.bridges.items()
                 if j.block[j.gate(b)] == block and j.below(v, x))
        inside = _inside(j, block)
        trial = 0
        while residual and all(j.block[y] == block for y, _ in marks):
            target = shortest(self.g, self.t, self.known, allowed=j.edges, cutoff=self.q)
            if gate not in target.dist:
                return
            child = shortest(self.g, gate, self.known, allowed=inside, cutoff=self.q)
            while marks:
                vertex, depth = marks[-1]
                if vertex in target.dist or vertex in child.dist:
                    break
                marks.pop()
            if not marks:
                self.note("no-mark", trial+1)
                return
            goal = min((target, child), key=lambda d: d.dist.get(vertex, inf))
            trial += 1
            self.note("search", trial, vertex, depth, goal.root, goal.dist[vertex])
            self._rewind(depth)
            failed = self._advance(goal.up(vertex), "search", self.gates)
            if failed is None:  # Arrival at t would have stopped the walk.
                if self.pos != gate:
                    raise AssertionError("gate trial missed both goals")
                self.anchor = len(self.steps)
                if not self._retry():
                    raise AssertionError("lost a viable gate")
                return
            marks.append((self.pos, len(self.steps)))
            residual = max(0, residual + self._length(depth) - ALPHA*self.cap)
            self.note("residual", trial, residual)
            if self._retry():
                return

    def _priority(self, attachment):
        """Use the recorded block up to its port, then current short routes."""
        port = attachment.port
        self.anchor = None
        approach = shortest(self.g, port, self.known, allowed=attachment.internal, stop=self.pos)
        self.note("attachment", port, approach.dist[self.pos])
        if self._advance(approach.up(self.pos), "attachment") is not None:
            return
        self.anchor = len(self.steps)
        rest = shortest(self.g, self.t, self.known, cutoff=self.q, stop=port)
        self.note("port", port, rest.dist[port])
        self._advance(rest.up(port), "port", self.gates)
        self._retry()

    def _primary_bridge(self, x, j, h, head):
        if any(v in head.dist for v in self.g.edges[h][:2]):
            return
        a = self._length()
        if a > GAMMA*self.cap:
            attachment = self.domains.intact(h, self.known)
            if attachment is not None:
                return self._priority(attachment)
        if not self.enabled:
            return

        fresh = shortest(self.g, self.s, self.known, cutoff=self.p)
        denied = self.domains.forbidden(self.g, fresh)
        route = shortest(self.g, self.s, self.known, stop=self.pos,
                         cutoff=min(a-1, (Z*self.cap)//1), forbidden_steps=denied)
        if self.pos not in route.dist:
            return
        reverse = route.up(self.pos)
        self.note("shortcut", route.dist[self.pos], tuple(reverse))
        depth = len(self.steps)
        self.anchor = None
        f = self._advance(reverse, "reverse")
        if f is None:
            if self.pos != self.s:
                raise AssertionError("return missed source")
            self.steps.clear()
            return
        d = self._length(depth)
        if d > C*self.cap:
            validate = self.rng.getrandbits(1) == 0
            self.note("validation", validate)
            if validate:
                self._rewind(0)
                prefix = reverse[reverse.index(f)+1:][::-1]
                self._advance(prefix, "validation")
            return

        # Removing h drops just its upstream side. Require the old block
        # of f to lie strictly beyond that bridge, toward the target.
        if f in j.edges and f not in j.bridges:
            block = j.block[self.pos]
            if j.below(block, j.gate(h)):
                self._gate_search(x, j, block, [(self.pos, len(self.steps))], d)


def _journey(graph, s, t, attempt, k, bitsource, notes):
    tr = OrientedTraveller(graph, s, t, attempt, bitsource=bitsource, notes=notes,
                           budgeted=k is not None)
    if s == t:
        return
    count = RESTART_COUNT if k is None else PUBLIC_RESTART
    if k == 0 or tr.rng.getrandbits(POLICY_BITS) < count:
        tr.note("strategy", "restart")
        tr.k = k
        restart_or_single(tr)
        return

    tr.note("strategy", "oriented")
    first = None
    while True:
        distance = shortest(graph, t, tr.known, stop=s).dist.get(s)
        if distance is None:
            raise ValueError("no surviving route")
        if first is None:
            index = tr.rng.getrandbits(GRID_BITS)
            first = distance * shift(index, GRID_BITS, RATIO)
        cap = grid(first, distance, RATIO)
        if tr.phase(cap):
            return
        first = cap * RATIO


def navigate(graph, s, t, attempt, *, bitsource=None, notes=None):
    """Use the policy for an unknown number of hidden closures."""
    _journey(graph, s, t, attempt, None, bitsource, notes)


def navigate_budgeted(graph, s, t, attempt, *, k, bitsource=None, notes=None):
    """Use a public bound k. Only the restart branch counts down to one."""
    if type(k) is not int or k < 0:
        raise ValueError("k must be a nonnegative integer")
    _journey(graph, s, t, attempt, min(k, len(graph.edges)), bitsource, notes)
