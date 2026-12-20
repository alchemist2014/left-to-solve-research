"""Online travel with selective shorter returns (paper/selective.tex).

navigate uses no count. navigate_budgeted accepts an upper bound. Both know
only the undirected map, their own bits and endpoint outcomes of attempted
steps. All prices used by the policy are rational.
"""

from fractions import Fraction
from math import inf

from .bridge import BridgeTraveller, _Arrived
from .graph import shortest
from .schedule import grid, shift
from .select_frames import Frames, danger_threshold, radius_edges, support
from .select_route import Departure, shortcut
from .select_rules import (
    ENABLE,
    P,
    PUBLIC_ENABLE,
    PUBLIC_PHASE,
    PUBLIC_RESTART,
    Q,
    RESTART,
    SHIFT_BITS,
    SIGMA,
    THRESHOLDS,
    WEIGHTS,
    Rules,
)

RATIO = 1 / P


class SelectiveTraveller(BridgeTraveller):
    """The open-step stack always records occurrences, even on a revisited road."""

    def _length(self, depth=0):
        return sum(self.g.edges[e][2] for e in self.steps[depth:])

    def _mark(self):
        self.anchor = (self.pos, len(self.steps))
        self.note("anchor", *self.anchor)

    def _follow(self, path, stage, *, suppress=()):
        """A normal forward trial. Prefixes and target approaches use _advance."""
        for e in path:
            h = self._advance((e,), stage)
            if h is not None:
                return h
            if e in self.tracked and e not in suppress:
                if self.pos != self.tracked[e]:
                    raise AssertionError("upstream crossing during tracked travel")
                self.note("gate", e, self.pos)
                self._mark()
            elif self.pos in self.trip.ports:
                self._mark()
        raise AssertionError("a terminal walk stopped short")

    def _tail(self, cutoff=inf):
        return shortest(
            self.g, self.t, self.known, allowed=self.trip.ids, cutoff=cutoff
        )

    def _retry(self):
        """Consume the last viable anchor. Do not move on a failed label test."""
        tried = False
        while self.anchor is not None:
            v, depth = self.anchor
            tail = self._tail(self.q)
            if v not in tail.dist:
                self.anchor = None
                break
            self._rewind(depth)
            if self.pos != v:
                raise AssertionError("lost an anchor occurrence")
            self.note("retry", v, depth, tail.dist[v])
            tried = True
            self._follow(tail.up(v), "retry")
        return tried

    def _local(self, block, edges, bound=inf, start=None):
        if start is None:
            start = self.pos
        labels = shortest(
            self.g, block.port, self.known, allowed=edges, cutoff=bound, stop=start
        )
        return labels.up(start) if start in labels.dist else None

    def _trial(self, block, path, stage, *, suppress=()):
        """Continue through the departure exterior. Retry before any other rule."""
        if self.pos == block.port:
            self._mark()
        onward = self._tail().up(block.port)
        h = self._follow(path + onward, stage, suppress=suppress)
        return None if self._retry() else h

    def _force(self, block, path, *, spill=False, suppress=()):
        self.note("alternative", block.kind, tuple(path), spill)
        h = self._trial(block, path, "alternative", suppress=suppress)
        if not spill or h is None or h not in self.trip.inside:
            return
        later = self.trip.inside[h]
        if later is block:
            return
        # The spill test is taken just before the new failure. Earlier changes
        # are taken into account without losing h itself from the test.
        active = radius_edges(self.g, later.ids, later.port, later.R, self.known - {h})
        test = support(self.g, active, later.port, later.R)
        if h in test.edges and h not in test.bridges:
            self.note("spill", h, later.kind)
            self._trial(later, self._local(later, test.edges), "spill")

    def _decide(self, block, path):
        """Only a failure internal to the new radius on a nonbridge can repeat."""
        number = 1
        working = block.ids
        while True:
            ids = radius_edges(self.g, working, block.port, block.R, self.known)
            updated = support(self.g, ids, block.port, block.R)
            if self.frames.order(block, path, updated, number) == "outer":
                return
            self.tracked.update((e, updated.gate(e)) for e in updated.bridges)
            h = self._trial(block, path, "proposal")
            if h not in updated.edges or h in updated.bridges:
                return
            number += 1
            working = updated.edges
            path = self._local(block, working)

    def _backup(self, block):
        start, depth = self.trip.backup(block)
        path = self._local(block, block.ids, block.R, start)
        if path is not None:
            self._rewind(depth)
            if self.pos != start:
                raise AssertionError("lost a backup occurrence")
            self.note("backup", start, block.kind)
            self._trial(block, path, "backup", suppress=block.ids)
            return True
        return False

    def _primary(self, h):
        cheap = self.trip.affordable(self.g, h)
        if h in self.trip.links:
            if not cheap and self.rules.enabled:
                self._return()
            return
        if self._retry():
            return
        block = self.trip.inside[h]
        chain = block.kind == "chain"
        if block in self.trip.tests:
            test = self.trip.tests[block]
            self.note("altered", block.kind, cheap, h in test.bridges)
            if cheap:
                if h not in test.bridges:
                    self._force(block, self._local(block, test.edges), spill=chain)
            elif not chain:
                path = self._local(block, block.ids, 2 * block.R)
                if path is None:
                    self._backup(block)
                else:
                    self._force(block, path, suppress=block.ids)
            return
        path = self._local(block, block.ids)
        d = self.trip.local_labels[block].dist[self.pos]
        length = sum(self.g.edges[e][2] for e in path)
        if cheap or block.W is None or length <= self.rules.T * self.cap + d:
            self._force(block, path, spill=cheap and chain)
        elif (block.high or block.kind == "ordinary") and length > danger_threshold(
            self.rules, self.cap, d
        ):
            if not self._backup(block):
                raise AssertionError("no route from the witness")
        else:
            self._decide(block, path)

    def _return(self):
        """Only an expensive failure on an explicit link can start this rule."""
        self.anchor = None
        route = shortcut(
            self.g,
            self.pos,
            self.s,
            self.known,
            self.trip.limits,
            self._length(),
            self.cap,
        )
        if route is None:
            return
        self.note("shortcut", tuple(route))
        depth = len(self.steps)
        reverse = self._advance(route, "reverse")
        if reverse is None:
            if self.pos != self.s:
                raise AssertionError("shortcut missed its source")
            self.steps.clear()
            return
        walked = self._length(depth)
        if walked <= self.rules.c * self.cap:
            self._response(reverse, walked)
        else:
            validate = self.rng.getrandbits(1) == 0
            self.note("validation", validate)
            if validate:
                self._rewind(0)
                self._advance(route[route.index(reverse) + 1 :][::-1], "validation")

    def _target(self, goal, path):
        """No anchors until the designated target is reached."""
        self.note("target", goal, tuple(path))
        depth = len(self.steps)
        h = self._advance(path, "approach")
        if h is not None:
            return self._length(depth)
        if self.pos != goal:
            raise AssertionError("missed a designated target")
        self._mark()
        if not self._retry():
            raise AssertionError("no short continuation at a designated target")
        return None

    def _further(self, block):
        self.frames.normalize()
        if block not in self.frames.attachments():
            return
        tail = self._tail(self.q).dist
        if block.gate not in tail:
            return
        labels = shortest(
            self.g,
            self.pos,
            self.known,
            allowed=block.ids,
            cutoff=self.rules.L_dagger * self.cap,
        )
        options = [
            v
            for v in block.goals
            if v in labels.dist
            and (
                (v == block.gate and labels.dist[v] <= self.q)
                or tail.get(v, inf) <= (self.rules.B - self.rules.T) * self.cap
            )
        ]
        if options:
            goal = min(options, key=lambda v: (labels.dist[v], v))
            block.settled = True
            self.note("draw", "further")
            take = self.rng.getrandbits(24) < SIGMA
            self.note("further", goal, take)
            if take:
                self._target(goal, labels.up(goal)[::-1])

    def _response(self, h, reverse=None):
        """Respond only to a surviving, still open invitation to explore."""
        self.anchor = None
        self.frames.normalize()
        block = self.trip.inside.get(h)
        if block not in self.frames.attachments() or block.settled:
            return
        tail = self._tail(self.q).dist
        if block.gate not in tail:
            return
        first = block.ids & self.known == {h}
        self.note("response", block.kind, first, reverse)
        if block.kind == "chain":
            block.settled = True
            if (
                first
                and reverse is None
                and tail[block.port] <= (block.W - self.rules.c) * self.cap
            ):
                self.note("draw", "chain", block.W)
                take = self.rng.getrandbits(24) < self.rules.rho(block.W)
                self.note("chain-test", take)
                if take:
                    self._target(block.port, self._local(block, block.ids))
        elif reverse is not None:
            block.settled = True
            if first and reverse > self.rules.T * self.cap:
                self._target(block.port, self._local(block, block.ids))
        else:
            approach = shortest(
                self.g,
                self.pos,
                self.known,
                allowed=block.ids,
                cutoff=self.rules.B * self.cap,
            )
            options = block.goals & approach.dist.keys()
            if options:
                if not first:
                    block.settled = True
                goal = min(options, key=lambda v: (approach.dist[v], v))
                b = self._target(goal, approach.up(goal)[::-1])
                if first and b is not None and b > self.rules.T * self.cap:
                    self._further(block)
            elif first:
                raise AssertionError("no affordable first target")

    def _trip(self, selection):
        self.trip = Departure(self.frames, selection)
        self.anchor = None
        self.tracked = self.trip.gates.copy()
        self.note(
            "plan",
            self.trip.join,
            self.trip.index,
            tuple(self.trip.prefix),
            tuple(self.trip.suffix),
        )
        h = self._advance(self.trip.prefix, "prefix")
        if h is not None:
            self._response(h)
            return
        self._mark()
        self._primary(self._follow(self.trip.suffix, "primary"))

    def phase(self, cap, *, disabled=False):
        """Run one cap in scaled units. A skipped cap consumes no setting bits."""
        if type(cap) not in (int, Fraction) or cap <= 0:
            raise ValueError("expected a positive rational cap")
        if self.pos != self.s or self.steps:
            raise ValueError("start a phase at the source")
        if self.s == self.t:
            return True
        self.cap, self.q = cap, Q * cap
        self.note("phase", cap)
        cutoff = ENABLE if self.k is None else PUBLIC_ENABLE
        self.rules = Rules(not disabled and self.rng.getrandbits(24) < cutoff)
        self.note("returns", self.rules.enabled)
        self.frames = Frames(
            self.g, self.s, self.t, self.known, self.rules, cap, self.rng, self.note
        )
        try:
            while (selection := self.frames.select()) is not None:
                self._trip(selection)
                self._rewind(0)
                self.note("restart", len(self.known))
        except _Arrived:
            self.note("reached", self.t)
            return True
        if self.s in shortest(self.g, self.t, self.known, cutoff=cap, stop=self.s).dist:
            raise AssertionError("exhausted a still feasible cap")
        self.note("exhausted", self.s)
        return False

    def optimistic(self):
        labels = shortest(self.g, self.t, self.known, stop=self.s)
        if self.s not in labels.dist:
            raise ValueError("no surviving route")
        return labels

    def restart(self, position=None):
        """Until arrival or the requested failed approach. Never switch at zero."""
        try:
            while True:
                self._advance(self.optimistic().up(self.s), "restart")
                walked = self._length()
                self._rewind(0)
                if position == len(self.known) and walked:
                    return walked
        except _Arrived:
            self.note("reached", self.t)
            return None


def _observed(tr, draw):
    for threshold, weight in zip(THRESHOLDS, WEIGHTS):
        if draw < weight:
            bits = 32 + (tr.k - 2).bit_length()
            position = 1 + (tr.rng.getrandbits(bits) * (tr.k - 1) >> bits)
            tr.note("observed", threshold, position)
            walked = tr.restart(position)
            return None if walked is None else walked / threshold
        draw -= weight
    raise AssertionError("mixture does not fill its draw")


def _journey(graph, s, t, attempt, k, bitsource, notes):
    tr = SelectiveTraveller(graph, s, t, attempt, k=k, bitsource=bitsource, notes=notes)
    if s == t:
        return
    draw = 0 if tr.k is not None and tr.k < 2 else tr.rng.getrandbits(24)
    if draw < (RESTART if tr.k is None else PUBLIC_RESTART):
        tr.note("strategy", "restart")
        tr.restart()
        return
    switched = tr.k is not None and draw >= PUBLIC_RESTART + PUBLIC_PHASE
    if switched:
        first = _observed(tr, draw - PUBLIC_RESTART - PUBLIC_PHASE)
        if first is None:
            return
    else:
        tr.note("strategy", "phases")
        distance = tr.optimistic().dist[s]
        first = distance * shift(tr.rng.getrandbits(SHIFT_BITS), SHIFT_BITS, RATIO)
    while True:
        cap = grid(first, tr.optimistic().dist[s], RATIO)
        if tr.phase(cap, disabled=switched):
            return
        first = cap * RATIO


def navigate(graph, s, t, attempt, *, bitsource=None, notes=None):
    """Use the count-free strategy."""
    _journey(graph, s, t, attempt, None, bitsource, notes)


def navigate_budgeted(graph, s, t, attempt, *, k, bitsource=None, notes=None):
    """Use the strategy given a public count bound."""
    if type(k) is not int or k < 0:
        raise ValueError("k must be a nonnegative integer")
    _journey(graph, s, t, attempt, k, bitsource, notes)
