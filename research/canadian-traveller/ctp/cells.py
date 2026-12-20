"""Online policies parameterized in the proof by realized cycle-rank loss.

Only the statuses at s and subsequent outcomes of incident attempts are
needed. No strategy takes a closure bound. All ordering decisions and
all distributional comparisons are exact over fair bits and rationals.
"""

from fractions import Fraction
from math import isqrt
from random import SystemRandom

from .cell_graph import RoadOrder
from .schedule import grid


def _note(notes, *event):
    if notes is not None:
        notes.append(event)


def _veto(records, a, z, C, W):
    """Check F(v)>I(v) and W F(v) v²>2C, sweeping grouped prices z-v."""
    ordered = sorted((m, pos) for pos, m in records if m <= z)
    before = 0
    for count, (m, pos) in enumerate(ordered, 1):
        before += pos < a
        if count < len(ordered) and ordered[count][0] == m:
            continue
        if before > len(ordered) - count and W * before * (z - m) ** 2 > 2 * C:
            return True
    return False


def _root_ceil(n, degree):
    """Ceiling of n**(1/degree), without a real-valued root."""
    lo, hi = 0, 1 << ((n.bit_length() + degree - 1) // degree)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**degree >= n:
            hi = mid
        else:
            lo = mid
    return hi


class _Pilot:
    def __init__(self, rng, roads, C, levels):
        self.C = C
        self.records = []
        ticket = rng.getrandbits(levels + 1)
        self.W = Fraction(1)
        for level in range(1, levels + 1):
            ticket -= 1 << (levels - level)
            if ticket < 0:
                self.W = Fraction(1, 1 << level)
                break
        z_bits = 2 + 5 * roads.bits + 2 * len(roads.graph.edges).bit_length()
        self.z = Fraction(4 * rng.getrandbits(z_bits), 1 << z_bits)


class _Round:
    def __init__(self, roads, cap, rng, notes):
        self.roads, self.cap, self.rng, self.notes = roads, cap, rng, notes
        self.order = roads.order(rng)
        self.p = [roads.price[arm] / cap for arm in self.order]
        self.samples = []
        self.N = 0
        self.marks = {}
        _note(notes, "round", cap, self.order)

    def select(self, triggers, now):
        t = 1 + len(self.samples)
        N = 1 << (t.bit_length() - 1)
        if N != self.N:
            self.N = N
            self.h = (
                sum(self.samples[N // 2 - 1 :]) / (N // 2) if N > 1 else Fraction(1)
            )
            _note(self.notes, "block", self.N, self.h)
            self.start_block()
        active = [
            i
            for i, arm in enumerate(self.order)
            if arm in triggers and triggers[arm] <= self.cap
        ]
        pos, q = self.pick(active)
        arm = self.order[pos]
        nominal = self.roads.nominal(arm, now)
        _note(self.notes, "choose", self.N, pos, arm, q, self.p[pos], nominal)
        return pos, arm, q

    def record(self, pos, m, width):
        U = Fraction(1 + self.rng.getrandbits(width), 1 << width)
        self.samples.append(m)
        _note(self.notes, "record", pos, m, U)
        return U


class _History(_Round):
    def start_block(self):
        self.n = max(4, isqrt(self.N))

    def pick(self, active):
        first = active[0]
        q = self.p[first]
        live = set(active)
        for i in range(first + 1, len(self.order)):
            # A cut still counts if the label at that position is disconnected.
            if i in self.marks and q <= self.marks[i]:
                break
            if i in live:
                q = min(q, self.p[i])
        limit = q + Fraction(1, self.n) + max(0, self.h - q) ** 2 * Fraction(1, 1 << 20)
        # There is a qualifying arm before the cut, by definition of q.
        return next(i for i in active if self.p[i] <= limit), q

    def failure(self, pos, q, bridge, prefix, old, new):
        m = min(self.p[pos], prefix / self.cap)
        U = self.record(pos, m, self.roads.bits)
        B = Fraction((1 << 17) * self.n, self.N)
        self.marks[pos] = max(self.marks.get(pos, 0), q + B / U)


class _Bridge(_Round):
    """Only current bridge failures advance the record or pilot clock."""

    pilot = None

    def start_block(self):
        L = self.N.bit_length()
        scale = Fraction(255 + L, 256)
        self.configure(L, scale)
        self.marks.clear()
        self.values = []
        # An existing pilot may outlive multiple ordinary blocks. Its own
        # records and C change only on installing a replacement.
        if self.rng.getrandbits(self.pilot_bits + 2 * (L - 1).bit_length()) == 0:
            self.pilot = _Pilot(self.rng, self.roads, self.C, 10 * L)
            _note(self.notes, "pilot", self.N, self.pilot.z, self.pilot.W)

    def moments(self, active):
        """Truncated squares and cubes at active prices in increasing order."""
        prices = self.roads.price
        records = sorted(self.values)
        count = first = second = third = 0
        for a in sorted({prices[self.order[i]] for i in active}):
            while count < len(records) and records[count] < a:
                m = records[count]
                first += m
                second += m * m
                third += m**3
                count += 1
            cubes = count * a**3 - 3 * a * a * first + 3 * a * second - third
            squares = count * a * a - 2 * a * first + second
            yield a, squares, cubes

    def finish(self, active, q, affordable):
        # The final choice uses the full order, including positions that
        # could not themselves set the reference price q.
        pilot = self.pilot
        if pilot is not None and not affordable(pilot.z):
            a = next(i for i in active if self.p[i] <= pilot.z)
            if not _veto(pilot.records, a, pilot.z, pilot.C, pilot.W):
                return a, q
        return next(i for i in active if affordable(self.p[i])), q

    def failure(self, pos, q, bridge, prefix, old, new):
        if not bridge:
            return
        value = self.roads.run_minimum(self.order, pos, old, new, self.cap)
        m = value / self.cap
        U = self.record(pos, m, 8 * self.roads.bits)
        self.values.append(value)
        self.marks[pos] = self.mark(U)
        if self.pilot is not None:
            self.pilot.records.append((pos, m))


class _Additive(_Bridge):
    pilot_bits = 30

    def configure(self, L, scale):
        Q = _root_ceil(self.N**2, 5)
        self.C = Q * scale**12
        self.epsilon = 1 / (8 * Q * scale**5)
        self.mu = 1 / (16 * scale**2)

    def mark(self, U):
        return self.epsilon / U

    def pick(self, active):
        denom = 3 * self.C * self.cap**3
        phi = {a: a / self.cap + cubes / denom for a, _, cubes in self.moments(active)}
        penalty = 0
        best = None
        cursor = 0
        for i in active:
            while cursor < i:
                penalty += self.marks.get(cursor, 0)
                cursor += 1
            raw = self.roads.price[self.order[i]]
            score = phi[raw] + penalty
            if best is None or score < best:
                best, q_raw = score, raw

        # B = C X(q). Compare against q + min(b0, sqrt(B/count)).
        q = q_raw / self.cap
        squares = sum((q_raw - m) ** 2 for m in self.values if m < q_raw)
        B = self.C + squares / self.cap**2
        b0 = self.mu * (B / self.N + (q - self.h) ** 2)
        count = max(1, sum(m <= (q + b0) * self.cap for m in self.values))

        def affordable(p):
            return p <= q or (p - q <= b0 and count * (p - q) ** 2 <= B)

        return self.finish(active, q, affordable)


class _Prefix(_Bridge):
    """Scan the order once, maintaining a decreasing prefix of price ranks."""

    pilot_bits = 80

    def configure(self, L, scale):
        Q = _root_ceil(self.N, 3)
        rho = Fraction(255 + L.bit_length(), 256)
        self.C = Q * scale**4
        self.b = 1 / (2 * scale**4 * rho)
        self.mu = 1 / (16 * rho)

    def mark(self, U):
        return U

    def shrink(self, prices, count, U, raw_minimum, B):
        # B = C X(r), r = raw_minimum / cap. If U > b/X(r), the entire
        # list passes. Otherwise p must be strictly below r and must
        # satisfy the strict squared inequality. Equality blocks.
        if U * B > self.b * self.C:
            return count
        factor = self.N * U**2 * B
        limit = (self.b * self.C * self.cap) ** 2
        while count:
            difference = raw_minimum - prices[count - 1]
            if difference > 0 and factor * difference**2 > limit:
                break
            count -= 1
        return count

    def pick(self, active):
        cap2 = self.cap**2
        B = {a: self.C + squares / cap2 for a, squares, _ in self.moments(active)}
        prices = list(B)  # Already sorted in the common sweep.
        count, cursor = len(prices), 0
        minimum = best = None
        for i in active:
            while cursor < i:
                if minimum is not None and cursor in self.marks:
                    count = self.shrink(
                        prices, count, self.marks[cursor], minimum, B[minimum]
                    )
                cursor += 1
            if not count:
                break
            raw = self.roads.price[self.order[i]]
            if raw <= prices[count - 1] and (best is None or raw < best):
                best = raw
            # A disqualified arm still updates the reference at later cuts.
            if minimum is None or raw < minimum:
                minimum = raw

        q = best / self.cap
        limit = q + self.mu * (B[best] / self.N + (q - self.h) ** 2)
        return self.finish(active, q, lambda p: p <= limit)


def navigate(
    graph,
    s,
    t,
    attempt,
    *,
    source_closed=(),
    mode="additive",
    bitsource=None,
    notes=None,
):
    """Walk to t via the callback attempt(physical_edge_id).

    Supply exactly the closed incident IDs observed at s in source_closed.
    Subsequent disclosures are needed only for the attempted steps. With
    notes enabled, budgets, nominal lengths and forward costs are in integer
    graph units. Prices, means and pilot thresholds are relative to the cap.
    """
    graph.validate_vertex(s)
    graph.validate_vertex(t)
    if mode not in ("history", "additive", "prefix"):
        raise ValueError("expected history, additive or prefix mode")
    closed = set()
    for edge in source_closed:
        graph.other(edge, s)
        closed.add(edge)
    if s == t:
        return

    roads = RoadOrder(graph, s, t, closed)
    rule = {"history": _History, "additive": _Additive, "prefix": _Prefix}[mode]
    rng = SystemRandom() if bitsource is None else bitsource
    P = 1 << roads.bits
    M = Fraction(P + 1, P)
    growth = M**P
    cap = min(roads.price.values()) * M ** rng.getrandbits(roads.bits)
    known = set()
    now = roads.tree
    current = None
    while True:
        triggers = roads.triggers(now, known, mode)
        if not triggers:
            raise ValueError("no surviving route")
        least = min(triggers.values())
        if current is None or least > cap:
            cap = grid(cap, least, growth)
            current = rule(roads, cap, rng, notes)
        pos, arm, q = current.select(triggers, now)
        result = roads.try_arm(arm, now, attempt)
        if result is None:
            return
        edge, prefix = result
        known.add(edge)
        new = roads.refresh(known)
        # This edge lay on the chosen site's simple path to t. Its
        # deletion splits a component iff that site loses its t label.
        bridge = roads.site[arm] not in new.dist
        _note(notes, "failure", edge, bridge, prefix)
        current.failure(pos, q, bridge, prefix, now, new)
        now = new
