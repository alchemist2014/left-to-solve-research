"""Finite random strategy for graphs that become trees on deleting the source.

Every simple route is represented by its first physical edge. All information
about closures comes from attempt(edge) on the walk. The constants in the main
rule are chosen for the asymptotic bound.
"""
from fractions import Fraction
from math import ceil, floor, isqrt
from random import SystemRandom
from typing import NamedTuple

from .schedule import grid


class _Routes:
    """Root the remaining tree at t. Name each child by its incoming edge."""

    def __init__(self, graph, s, t, attempt, budget):
        self.attempt = attempt
        self.budget = budget
        self.excluded = set()
        self.price = {}
        self.toward = {}
        self.children = {}
        incoming = {t: None}
        distance = {t: 0}
        vertices = [t]
        for v in vertices:
            parent = incoming[v]
            children = self.children[parent] = []
            for w, length, edge in graph.adj[v]:  # In physical ID order.
                if edge == parent:
                    continue
                self.toward[edge] = parent
                children.append(edge)
                if w == s:
                    self.price[edge] = distance[v] + length
                elif w in incoming:
                    raise ValueError("deleting the source must leave a tree")
                else:
                    incoming[w] = edge
                    distance[w] = distance[v] + length
                    vertices.append(w)
        if len(vertices) != graph.n - 1:
            raise ValueError("deleting the source must leave a connected tree")
        if not self.price:
            raise ValueError("no source to target route")

        # Prune once, before any prices are bucketed or any closure is known.
        for v in reversed(vertices):
            e = incoming[v]
            self.children[e] = [f for f in self.children[e]
                                if f in self.price or self.children[f]]
        self.branches = []
        stack = [None]
        while stack:
            edge = stack.pop()
            children = self.children.get(edge, ())
            if len(children) > 1:
                self.branches.append(edge)
            stack.extend(reversed(children))

    def order(self, rng):
        # Draw in fixed preorder, then traverse with those reversals.
        flips = {e for e in self.branches if rng.getrandbits(1)}
        stack = [None]
        while stack:
            edge = stack.pop()
            if edge in self.price:
                yield edge
            else:
                children = self.children[edge]
                stack.extend(children if edge in flips else reversed(children))

    def probe(self, edge):
        """Stop at t, or retrace to s and return the failed edge and lost leaves."""
        prefix = []
        while edge is not None:
            if not self.attempt(edge):
                for link in reversed(prefix):
                    if not self.attempt(link):
                        raise ValueError("the state of a traversed edge changed")
                if not self.budget:
                    raise ValueError("more closures than the public bound")
                self.budget -= 1
                return edge, self._exclude(edge)
            prefix.append(edge)
            edge = self.toward[edge]
        return None

    def _exclude(self, edge):
        # Return the exact set of leaves still available under edge just
        # before this failure, including those outside the search window.
        lost = []
        stack = [edge]
        while stack:
            e = stack.pop()
            if e in self.excluded:
                continue
            self.excluded.add(e)
            if e in self.price:
                lost.append(e)
            else:
                stack.extend(self.children[e])
        return lost


def _exp(x, degree):
    value = Fraction(1)
    for i in range(degree, 0, -1):
        value = 1 + value * x / i
    return value


def _buckets(routes, minimum, ratio, shift):
    """Jump to each occupied [a, a*ratio) on one common shifted grid."""
    price = routes.price
    leaves = sorted(price, key=price.get)
    index = 0
    while index < len(leaves):
        edge = leaves[index]
        if edge in routes.excluded:
            index += 1
            continue
        p = Fraction(price[edge], minimum)
        cap = grid(shift, p, ratio)
        a = cap if cap == p else cap / ratio
        unit = minimum * a
        end = unit * ratio
        bucket = {}
        while index < len(leaves) and price[leaves[index]] < end:
            e = leaves[index]
            if e not in routes.excluded:
                bucket[e] = price[e]
            index += 1
        yield unit, bucket


def _bits(n):
    return (n - 1).bit_length()


def _draw(rng, width, choices, default):
    """One dyadic draw for ordered (negative log probability, outcome) pairs."""
    ticket = rng.getrandbits(width)
    for exponent, outcome in choices:
        ticket -= 1 << (width - exponent)
        if ticket < 0:
            return outcome
    return default


class _Pilot(NamedTuple):
    low: Fraction
    z: Fraction
    threshold: Fraction

    def veto(self, records, y):
        # Sweep Z-v through distinct m < Z. At ties, ALL equal records
        # leave I together, and only positions before y contribute to F.
        ordered = sorted((m, pos) for pos, m in records if m <= self.z)
        before = 0
        for count, (m, pos) in enumerate(ordered, 1):
            before += pos < y
            if count < len(ordered) and ordered[count][0] == m:
                continue
            inside = len(ordered) - count
            if before > inside and before * (self.z - m)**2 > self.threshold:
                return True
        return False


def _pilot(rng, K, Q, ratio, leaves):
    H, J = _bits((2*K)**6), _bits(3*Q)
    types = ((48 + i//2 + j//128, (i, j))
             for i in range(1, H + 1) for j in range(J + 1))
    pair = _draw(rng, 48 + H//2 + J//128, types, None)
    if pair is None:
        return None
    i, j = pair
    weights = ((2 + (9*l + 7)//8, l) for l in range(H + 1))
    level = _draw(rng, 2 + (9*H + 7)//8, weights, -1)
    W = Fraction(1, 1 << (level + 1))
    bits = _bits((leaves + 1) * (K + 2) * K**2)
    z = 1 + (ratio - 1) * Fraction(rng.getrandbits(bits), 1 << bits)
    return _Pilot(z - Fraction(100 * (i + 1)**2 * (1 << j), Q), z, 2*Q / W)


class _Main:
    """The marker and pilot history is private to one bucket.

    Prices in the scan and records are integers. Dividing by unit gives
    bucket-normalized prices, so a sum of squares needs only one division.
    """

    def __init__(self, rng, K, bits, ratio, leaves, unit):
        Q = 1
        while Q**3 < K:
            Q += 1
        self.K, self.Q = K, Q
        self.rng = rng
        self.unit = unit
        self.unit_squared = unit**2
        self.pilot = _pilot(rng, K, Q, ratio, leaves)
        self.label_bits = 96 + bits
        self.records = []
        self.mean = Fraction(1)

    def record(self, x, q, m, failed, notes):
        self.records.append((x, m))
        if notes is not None:
            notes.append(("failure", failed, q / self.unit, m / self.unit))
        return self.rng.getrandbits(self.label_bits) + 1, q

    def loss(self, q):
        return sum((q - m)**2 for _, m in self.records if m < q) / self.unit_squared

    def blocks(self, marker, q):
        label, old_q = marker
        scale = 1 << (self.label_bits - 84)
        if label > scale:
            return False
        # Raise (12.1) to power 64 to test the fractional exponents exactly.
        jump = max(1, (q - old_q) * self.Q / self.unit)
        load = 1 + self.loss(q) / self.Q
        return Fraction(label, scale)**64 * load**72 * jump <= 1

    def choose(self, window, costs, q):
        t = len(self.records) + 1
        power = t.bit_length() - 1
        N = 1 << power
        if t == N and N > 1:
            self.mean = sum(m for _, m in self.records[N//2 - 1:]) / ((N//2) * self.unit)
        eta = Fraction(1, 1 << (2 * power // 3))
        price = q / self.unit
        cutoff = price + eta + ((price - self.mean)**2 + self.loss(q) / self.K) / (1 << 30)
        limit = floor(cutoff * self.unit)
        x = next(i for i in window if costs[i] <= limit)
        pilot = self.pilot
        if pilot and cutoff < pilot.z and pilot.low <= costs[x] / self.unit < pilot.z:
            limit = floor(pilot.z * self.unit)
            y = next(i for i in window if costs[i] <= limit)
            records = ((pos, m / self.unit) for pos, m in self.records)
            if y < x and not pilot.veto(records, y):
                return y
        return x


def _search(routes, order, prices, rule, notes):
    """Try one bucket, retaining markers even under larger exclusions."""
    costs = [prices[e] for e in order]
    markers = {}
    start = 0
    while start < len(order):
        if order[start] in routes.excluded:
            start += 1
            continue
        window = [start]
        q = costs[start]
        for i in range(start + 1, len(order)):
            if i in markers and (rule is None or rule.blocks(markers[i], q)):
                break
            if order[i] not in routes.excluded:
                window.append(i)
                q = min(q, costs[i])
        if rule is None:
            x = next(i for i in window if costs[i] == q)
        else:
            x = rule.choose(window, costs, q)
        failure = routes.probe(order[x])
        if failure is None:
            return True
        if rule is None:
            markers[x] = True
        else:
            failed, lost = failure
            m = min(prices[e] for e in lost if e in prices)
            markers[x] = rule.record(x, q, m, failed, notes)
    return False


def navigate(graph, s, t, attempt, *, k, bitsource=None, notes=None, mode="auto"):
    """Use public k and the actual simple-route spread to select a strategy.

    For distinct endpoints the graph after deleting s must be a connected
    tree. Source loops are ignored. Direct and parallel source links are
    separate leaves. Modes "main" and "dfs" force individual rules for
    tests and do not carry the full spread-dependent guarantee of "auto".
    """
    graph.validate_vertex(s)
    graph.validate_vertex(t)
    if type(k) is not int or k < 0:
        raise ValueError("k must be a nonnegative integer")
    if mode not in ("auto", "main", "dfs"):
        raise ValueError("unknown source-deletion tree mode")
    if s == t:
        return
    K = min(k, len(graph.edges)) + 1
    routes = _Routes(graph, s, t, attempt, K - 1)
    price = routes.price
    minimum, maximum = min(price.values()), max(price.values())
    if k == 0:
        routes.probe(min(price, key=lambda e: (price[e], e)))
        return

    rng = SystemRandom() if bitsource is None else bitsource
    bits = _bits(K**2)
    spread = Fraction(maximum - minimum, minimum)
    dfs = mode == "dfs" or (mode == "auto" and K * spread <= 1)
    tiers = None
    if mode == "auto" and not dfs and K * spread**3 <= 1:
        dfs = rng.getrandbits(bits) < ceil(8 * spread * (1 << bits))
        if not dfs:
            count = 1 + isqrt(ceil(K * spread) - 1)
            tiers = {e: min(count - 1, (p - minimum) * count // (maximum - minimum))
                     for e, p in price.items()}
    if dfs:
        for e in routes.order(rng):
            if e not in routes.excluded and routes.probe(e) is None:
                return
    else:
        ratio = _exp(1, bits + 3)
        shift = _exp(Fraction(rng.getrandbits(bits), 1 << bits), bits + 3)
        for unit, bucket in _buckets(routes, minimum, ratio, shift):
            order = [e for e in routes.order(rng) if e in bucket]
            rule = _Main(rng, K, bits, ratio, len(price), unit) if tiers is None else None
            if _search(routes, order, bucket if tiers is None else tiers, rule, notes):
                return
    raise ValueError("no surviving route")
