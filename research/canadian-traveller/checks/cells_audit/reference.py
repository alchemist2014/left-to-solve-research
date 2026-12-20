"""Direct finite-policy oracle. Only the trip simulator sees hidden closures."""

from collections import Counter
from fractions import Fraction as F
from math import isqrt
from random import Random

from . import prefix
from .geometry import Geometry


class Draws:
    """Bias valid words toward rare branches. This cannot estimate probabilities."""

    def __init__(self, seed):
        self.rng = Random(seed)
        self.tape = []

    def __call__(self, width, kind=""):
        word = self.rng.getrandbits(width)
        top = 2**width - 1
        if kind == "pilot":
            word = int(self.rng.randrange(3) == 0)
        elif kind == "threshold":
            word = self.rng.choice([word, word, word, 0, top, 2 ** (width - 2)])
        elif kind == "mark":
            word = self.rng.choice([0, word, word, word, top])
        elif kind == "shift":
            word = self.rng.choice([word, word, top])
        self.tape.append((width, word))
        return word


def veto(records, a, z, coefficient, weight):
    """Recount both sets for every eligible price, including tied prices."""
    for _, m, _ in records:
        if m < z:
            before = sum(i < a and value <= m for i, value, _ in records)
            inside = sum(m < value <= z for _, value, _ in records)
            if before > inside and before > 2 * coefficient / (weight * (z - m) ** 2):
                return True
    return False


class Round:
    def __init__(self, model, cap):
        self.roads = model.roads
        self.bits = model.bits
        self.notes = model.notes
        self.stats = model.stats
        self.mode = model.mode
        self.cap = cap
        self.seq = self.roads.order(self.bits)
        self.price = [self.roads.price[e] / cap for e in self.seq]
        self.notes.append(("round", cap, self.seq))
        self.records = []
        self.pilot = None
        self.N = 0

    def _pilot_coin(self, levels):
        pilot_bits = 80 if self.mode == "prefix" else 30
        if self.bits(pilot_bits + 2 * (levels - 1).bit_length(), "pilot") != 0:
            if self.pilot:
                self.stats["keep"] += 1
            return
        limit = 10 * levels
        ticket = self.bits(limit + 1)
        weight = F(1)
        for j in range(1, limit + 1):
            if ticket < 2**limit - 2 ** (limit - j):
                weight = F(1, 2**j)
                break
        width = 2 + 5 * self.roads.bits + 2 * len(self.roads.edges).bit_length()
        z = F(self.bits(width, "threshold"), 2 ** (width - 2))
        self.stats["redraw" if self.pilot else "install"] += 1
        self.pilot = (len(self.records), self.C, z, weight)
        self.notes.append(("pilot", self.N, z, weight))

    def _next_block(self):
        self.N = 1 if not self.N else 2 * self.N
        prior = [
            m
            for j, (_, m, _) in enumerate(self.records, 1)
            if self.N <= 2 * j < 2 * self.N
        ]
        self.h = sum(prior) / len(prior) if prior else F(1)
        self.notes.append(("block", self.N, self.h))
        if self.mode == "history":
            self.n = max(4, isqrt(self.N))
            self.B = F(2**17 * self.n, self.N)
            return

        levels = self.N.bit_length()
        if self.mode == "prefix":
            self.C, _, _ = prefix.parameters(self.N)
        else:
            Q = next(q for q in range(1, self.N + 1) if q**5 >= self.N**2)
            scale = 1 + F(levels - 1, 256)
            self.C = Q * scale**12
            self.mu = F(1, 16) / scale**2
            self.epsilon = F(1, 8 * Q) / scale**5
        self._pilot_coin(levels)

    def _history(self, live):
        # Keep every historical mark, even duplicate positions. Recompute
        # each mark's full prefix independently and take the earliest stop.
        cutoff = len(self.seq)
        for i, _, threshold in self.records:
            if i > live[0] and min(self.price[j] for j in live if j < i) <= threshold:
                cutoff = min(cutoff, i)
        window = [j for j in live if j < cutoff]
        q = min(self.price[j] for j in window)
        tolerance = F(1, self.n) + max(0, self.h - q) ** 2 * F(1, 2**20)
        return next(i for i in window if self.price[i] <= q + tolerance), q

    def _additive(self, live):
        block = self.records[self.N - 1 :]

        def score(i):
            cubes = sum(max(0, self.price[i] - m) ** 3 for _, m, _ in block)
            toll = sum(weight for k, _, weight in block if k < i)
            return self.price[i] + cubes / (3 * self.C) + toll

        q = self.price[min(live, key=score)]
        X = 1 + sum(max(0, q - m) ** 2 for _, m, _ in block) / self.C
        width = self.mu * (self.C * X / self.N + (q - self.h) ** 2)
        count = max(1, sum(m <= q + width for _, m, _ in block))
        square = min(width**2, self.C * X / count)

        def within(value):
            return max(0, value - q) ** 2 <= square

        return self._pilot_choice(live, q, within)

    def _prefix(self, live):
        block = self.records[self.N - 1 :]
        q, limit = prefix.cutoff(self.N, self.h, self.price, live, block)
        if q > min(self.price[i] for i in live):
            self.stats["prefix_minimum_changed"] += 1
        return self._pilot_choice(live, q, lambda value: value <= limit)

    def _pilot_choice(self, live, q, within):
        x = next(i for i in live if within(self.price[i]))
        if self.pilot and not within(self.pilot[2]):
            offset, coefficient, z, weight = self.pilot
            a = next(i for i in live if self.price[i] <= z)
            if veto(self.records[offset:], a, z, coefficient, weight):
                self.stats["veto"] += 1
                self.stats["veto_changed"] += a != x
            else:
                self.stats["raise"] += 1
                self.stats["raise_changed"] += a != x
                x = a
        return x, q

    def select(self, active, now):
        if len(self.records) + 1 >= 2 * self.N:
            self._next_block()
        live = [i for i, e in enumerate(self.seq) if e in active]
        if self.mode == "history":
            x, q = self._history(live)
        elif self.mode == "prefix":
            x, q = self._prefix(live)
        else:
            x, q = self._additive(live)
        arm = self.seq[x]
        length = self.roads.edges[arm][2] + now[self.roads.sites[arm]]
        if length > (1 if self.mode == "history" else 3) * self.cap:
            raise ValueError("reference route exceeded its cap multiplier")
        self.notes.append(("choose", self.N, x, arm, q, self.price[x], length))
        return x, q

    def _minimum(self, x, old, now):
        # Test every candidate interval directly, without expanding a run.
        def in_run(i):
            lo, hi = sorted((x, i))
            return all(
                self.roads.sites[self.seq[j]] not in now for j in range(lo, hi + 1)
            )

        return min(
            self.price[i]
            for i, arm in enumerate(self.seq)
            if in_run(i) and self.price[i] <= 1 and self.roads.sites[arm] in old
        )

    def record(self, x, q, prefix, old, now):
        if self.mode != "history":
            m = self._minimum(x, old, now)
            width = 8 * self.roads.bits
        else:
            m = min(self.price[x], prefix / self.cap)
            width = self.roads.bits
        label = F(self.bits(width, "mark") + 1, 2**width)
        self.notes.append(("record", x, m, label))
        if self.mode == "prefix":
            mark = label
        elif self.mode == "additive":
            mark = self.epsilon / label
        else:
            mark = q + self.B / label
        self.records.append((x, m, mark))


class Model:
    def __init__(self, graph, s, t, observed, mode, seed):
        self.roads = Geometry(graph, s, t, observed)
        self.bits = Draws(seed)
        self.mode = mode
        self.notes = []
        self.actions = []
        self.stats = Counter()

    def walk(self, blocked):
        """Return whether the journey reaches the target, recording every choice."""
        if not self.roads.sites:
            return False
        P = 2**self.roads.bits
        ratio = 1 + F(1, P)
        cap = min(self.roads.price.values()) * ratio ** self.bits(
            self.roads.bits, "shift"
        )
        known = set()
        now, parent = self.roads.labels(known)
        current = None
        while any(v in now for v in self.roads.sites.values()):
            active = self.roads.active(now, known, cap, self.mode != "history")
            if not active:
                cap *= ratio**P
                current = None
                continue
            if current is None:
                current = Round(self, cap)
            x, q = current.select(active, now)
            trip = self.roads.trip(current.seq[x], parent, blocked, self.actions)
            if trip is None:
                return True
            edge, prefix = trip
            if edge in known:
                raise ValueError("reference repeated a failure")
            bridge = self.roads.bridge(edge, known)
            self.stats["bridge" if bridge else "nonbridge"] += 1
            known.add(edge)
            old = now
            now, parent = self.roads.labels(known)
            self.notes.append(("failure", edge, bridge, prefix))
            if bridge or self.mode == "history":
                current.record(x, q, prefix, old, now)
        return False
