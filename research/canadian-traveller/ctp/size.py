"""Finite randomized policies for a tree after deleting the source.

See paper/size.tex. Only the public graph, k and the result of an attempted
edge enter a decision. Buckets share permanent exclusions. Each order in a
bucket covers *all* routes, so a marker can start at an unavailable leaf.
"""

from fractions import Fraction as F
from math import ceil
from random import SystemRandom

from . import apex
from .apex import _Pilot, _Routes, _bits, _buckets, _draw, _exp


def floor_power(x, n=1):
    """Largest integral power of two no greater than the positive nth root."""
    if x <= 0 or type(n) is not int or n < 1:
        raise ValueError("a positive radicand and degree are required")
    # The difference of the two bit counts is at most one too large.
    d = (x.numerator.bit_length() - x.denominator.bit_length()) // n
    value = F(2) ** d
    return value if value**n <= x else value / 2


def ceil_power(x, n=1):
    value = floor_power(x, n)
    return value if value**n == x else 2 * value


def select(K, D, eps):
    """Compare thirtieth powers. Earlier options win all ties."""
    x = K * eps
    companion = min(x**30, x**15, K**10)
    wide = K**6 * D**12
    narrow = (x * D) ** 10
    if companion <= min(wide, narrow):
        return "companion"
    return "wide" if wide <= narrow else "narrow"


def blocks(label, loss, G):
    """Test a general wide marker at the running window minimum."""
    return (1 << 50) * label * (G + loss) <= G


def mark_credit(position, start, price, cutoff, unready):
    """A replacement beyond the cutoff always has a singleton marker."""
    if price > cutoff:
        return position, False
    return start, unready


class _Paths:
    """Binary refinement and heavy paths, independent of the random order.

    Each physical node has the ID of its entering edge. Only this class sees
    virtual nodes with negative IDs, including root -1. No recursion is needed.
    """

    def __init__(self, routes):
        binary = self.binary = {}
        virtual = -1
        for node, kids in routes.children.items():
            if not kids:
                continue
            p = -1 if node is None else node
            for child in kids[:-2]:
                virtual -= 1
                binary[p] = (child, virtual)
                p = virtual
            binary[p] = tuple(kids[-2:])

        stack = [-1]
        self.branch = []
        self.preorder = []
        while stack:
            p = stack.pop()
            self.preorder.append(p)
            if p in binary:
                if len(binary[p]) == 2:
                    self.branch.append(p)
                stack.extend(reversed(binary[p]))

        size = {}
        for p in reversed(self.preorder):
            size[p] = sum(size[x] for x in binary[p]) if p in binary else 1
        self.head = {-1: -1}
        self.above = {-1: None}
        for p in self.preorder:
            if p in binary:
                heavy = max(binary[p], key=size.get)
                for x in binary[p]:
                    if x == heavy:
                        self.head[x] = self.head[p]
                    else:
                        self.head[x] = x
                        self.above[x] = self.head[p]

    def ancestors(self, leaf):
        h = self.head[leaf]
        path = []
        while h is not None:
            path.append(h)
            h = self.above[h]
        return reversed(path)

    def order(self, rng):
        flips = {p for p in self.branch if rng.getrandbits(1)}
        order = []
        stack = [-1]
        while stack:
            p = stack.pop()
            if p in self.binary:
                children = self.binary[p]
                stack.extend(children if p in flips else reversed(children))
            else:
                order.append(p)
        return order

    def intervals(self, order):
        intervals = {x: (j, j) for j, x in enumerate(order)}
        for p in reversed(self.preorder):
            if p in self.binary:
                parts = [intervals[x] for x in self.binary[p]]
                intervals[p] = min(a for a, _ in parts), max(b for _, b in parts)
        return intervals


def _pilot(K, J, B, M, G, rng):
    if rng.getrandbits(30):
        return None
    W = _draw(rng, J, ((j, F(1, 1 << j)) for j in range(1, J + 1)), F(1))
    width = _bits((M + 1) * (K + 1) ** 5)
    z = 1 + (B - 1) * F(rng.getrandbits(width), 1 << width)
    return _Pilot(F(0), z, 2 * G / W)


class _Bucket:
    """Records and arithmetic in local units, for one nonempty bucket."""

    def __init__(self, K, D, B, M, rng, *, antichain, increment):
        self.K, self.B, self.rng = K, B, rng
        self.J = _bits((2 * K) ** 12)
        self.records = []
        self.credits = {}
        self.markers = {}
        self.mean = F(1)
        self.pilot = None
        self.general = not antichain and increment is None
        self.increment = increment
        if increment is not None:
            Q, _ = increment
            self.count = F(Q, D)
        else:
            depth = min(D, K)
            self.weight = 1 if antichain else self.J
            Q = ceil_power(F(K * depth**2, self.weight), 5)
            self.G = (1 << 128) * Q
            self.count = Q / depth
            self.sigma = self.count / self.weight
            self.eta = depth * self.weight / Q**3
            if self.general:
                self.pilot = _pilot(K, self.J, B, M, self.G, rng)

    def loss(self, v):
        return sum((v - m) ** 2 for _, m in self.records if m < v)

    def window(self, available, costs):
        window = []
        q = self.B
        for pos, price in enumerate(costs):
            if window and pos in self.markers:
                if not self.general:
                    break
                loss = self.loss(q)
                if any(blocks(label, loss, self.G) for label in self.markers[pos]):
                    break
            if pos in available:
                window.append(pos)
                q = min(q, price)
        return window, q

    def thresholds(self, q):
        """Return the cutoff and the two readiness thresholds. Zero waives a test."""
        if self.increment is not None:
            cutoff = min(self.B, q + self.increment[1])
            return cutoff, self.count if self.count >= 1 else 0, 0

        trial = len(self.records) + 1
        N = 1 << (trial.bit_length() - 1)
        if trial == N and N > 1:
            self.mean = sum(m for _, m in self.records[N // 2 - 1 :]) / (N // 2)
        eta = self.eta * ceil_power(F(self.K, N), 2)
        sigma = self.sigma * floor_power(F(N, self.K), 4)
        d = abs(q - self.mean)
        delta = eta
        factor = 0
        if d**2 * sigma >= eta:
            band = int(floor_power(d**2 * sigma / eta, 2))
            j = band.bit_length() - 1
            weighted = sigma / (1 << (j // 2))
            delta = min(d / 2, eta + weighted * d**2)
            factor = (1 << 80) * self.weight * weighted
        T = min(self.B, q + delta)
        R = 1 + self.loss(T) / self.G if self.general else 1
        count = self.count * R
        return T, count if count >= 1 else 0, factor * R * d**2 if factor >= 1 else 0

    def choose(self, window, costs, q, order, paths, intervals):
        cutoff, count, variance = self.thresholds(q)
        y = next(i for i in window if costs[i] <= cutoff)
        eligible = None
        lo = hi = y
        for head in paths.ancestors(order[y]):
            n, deviation = self.credits.get(head, (0, 0))
            if n < count or deviation < variance:
                lo, hi = intervals[head]
                eligible = head
                break
        x = min((i for i in window if lo <= i <= hi), key=costs.__getitem__)
        trial = False
        if self.pilot and costs[x] < self.pilot.z:
            z = self.pilot.z
            candidate = next(i for i in window if costs[i] <= z)
            if not self.pilot.veto(self.records, candidate):
                x, trial = candidate, True
        marker, credit = mark_credit(x, lo, costs[x], cutoff, eligible is not None)
        return x, marker, eligible if credit else None, cutoff, trial

    def fail(self, x, m, price, marker, credit):
        self.records.append((x, m))
        label = F(self.rng.getrandbits(self.J) + 1, 1 << self.J) if self.general else None
        self.markers.setdefault(marker, []).append(label)
        if credit is not None:
            n, deviation = self.credits.get(credit, (0, 0))
            self.credits[credit] = n + 1, deviation + (price - self.mean) ** 2


def _search(routes, paths, order, unit, current, rule, notes):
    intervals = paths.intervals(order)
    costs = [F(routes.price[x], unit) for x in order]
    position = {x: j for j, x in enumerate(order)}
    available = {position[x] for x in current}
    while available:
        window, q = rule.window(available, costs)
        x, marker, credit, cutoff, trial = rule.choose(window, costs, q, order, paths, intervals)
        failure = routes.probe(order[x])
        if failure is None:
            return True
        edge, lost = failure
        # lost lists every live route in T_edge just before exclusion,
        # even if it lay beyond a marker or belonged to a later bucket.
        m = min(costs[position[e]] for e in lost)
        available.difference_update(position[e] for e in lost)
        rule.fail(x, m, costs[x], marker, credit)
        if notes is not None:
            notes.append(
                dict(
                    edge=order[x],
                    position=x,
                    failure=edge,
                    price=costs[x],
                    minimum=m,
                    q=q,
                    cutoff=cutoff,
                    marker=marker,
                    credit=intervals.get(credit),
                    owner=intervals[paths.head[edge]],
                    pilot=trial,
                )
            )
    return False


def navigate(graph, s, t, attempt, *, k, bitsource=None, notes=None, mode="auto", antichain=False):
    """Try routes in a graph that leaves a tree on deleting the source.

    Auto selects a bound using the spread of all public route prices.
    "wide" and "narrow" force the two route-count rules. Set antichain
    only with a prior guarantee of at most one failure along each route.
    Under auto, a companion strategy retains its own trace format.
    """
    graph.validate_vertex(s)
    graph.validate_vertex(t)
    if type(k) is not int or k < 0:
        raise ValueError("k must be a nonnegative integer")
    if type(antichain) is not bool or mode not in ("auto", "wide", "narrow"):
        raise ValueError("invalid promise or strategy")
    if s == t:
        return
    K = 1 + min(k, len(graph.edges))
    routes = _Routes(graph, s, t, attempt, K - 1)
    prices = routes.price
    if not k:
        routes.probe(min(prices, key=lambda e: (prices[e], e)))
        return

    M = len(prices)
    D = M.bit_length()
    minimum = min(prices.values())
    eps = F(max(prices.values()) - minimum, minimum)
    if mode == "auto":
        mode = select(K, D, eps)
        if mode == "companion":
            return apex.navigate(graph, s, t, attempt, k=k, bitsource=bitsource, notes=notes)
    rng = bitsource if bitsource is not None else SystemRandom()
    paths = _Paths(routes)
    shift_bits = _bits(K**2)
    U = 1 << shift_bits
    narrow = None
    if mode == "narrow":
        small = K * eps * D
        if small < 1 or (not antichain and rng.getrandbits(shift_bits) < ceil(8 * U * eps)):
            for edge in paths.order(rng):
                if edge not in routes.excluded and routes.probe(edge) is None:
                    return
            raise ValueError("no surviving route")
        narrow = ceil_power(small, 3)
    B = _exp(1, shift_bits + 3)
    shift = _exp(F(rng.getrandbits(shift_bits), U), shift_bits + 3)
    for unit, current in _buckets(routes, minimum, B, shift):
        order = paths.order(rng)
        increment = None if narrow is None else (narrow, eps * minimum / (narrow * unit))
        rule = _Bucket(K, D, B, M, rng, antichain=antichain, increment=increment)
        if _search(routes, paths, order, unit, current, rule, notes):
            return
    raise ValueError("no surviving route")
