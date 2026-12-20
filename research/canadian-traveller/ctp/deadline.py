"""Minimum paid information for a hard travel bound and at most one closure.

The clear input and each feasible single physical deletion must satisfy the
bound. Exact mode minimizes total query price, breaking ties by clear distance.
The exact weighted version can use pseudopolynomial time. Supply epsilon
for the approximation scheme. Only query prices are ever rounded.

Lengths and extra are integers in units of 1/net.graph.scale. Ratios and
epsilon are exact. Use the larger road-study solver for large networks.
"""
from dataclasses import dataclass
from fractions import Fraction
from heapq import heappop, heappush
from math import inf

from .guarantee import _backward, _observe, _query, _search


@dataclass(frozen=True)
class Plan:
    net: object
    s: int
    t: int
    ratio: Fraction
    extra: int
    path: tuple
    queries: tuple
    cost: int
    length: int


def _nonnegative(x):
    return type(x) is int and x >= 0


def _lengths(net, t, failed):
    """Distances to t without the indicated link in either direction."""
    d = [None] * net.graph.n
    d[t] = 0
    heap = [(0, t)]
    while heap:
        length, y = heappop(heap)
        if length != d[y]:
            continue
        for x, w, e in net.incoming[y]:
            if e != failed and (d[x] is None or d[x] > length + w):
                d[x] = length + w
                heappush(heap, (d[x], x))
    return d


class _Profile:
    """Cache only the three relevant distances of each deletion."""
    def __init__(self, net, s, t, extra, prices):
        g = net.graph
        g.validate_vertex(s)
        g.validate_vertex(t)
        if not _nonnegative(extra):
            raise ValueError("extra must be a nonnegative integer")
        if prices is None:
            prices = (1,) * len(g.edges)
        if (not isinstance(prices, (list, tuple)) or len(prices) != len(g.edges)
                or not all(_nonnegative(p) for p in prices)):
            raise ValueError("expected one nonnegative integer query price per link")
        self.net, self.s, self.t = net, s, t
        self.extra, self.prices = extra, tuple(prices)
        self.clear = _lengths(net, t, None)
        if self.clear[s] is None:
            raise ValueError("no surviving path is possible")
        self.deleted = {}

    def permits(self, ratio):
        return lambda cost, opt: (cost - self.extra) * ratio.denominator <= opt * ratio.numerator

    def late(self, u, e, length, permits):
        if e not in self.deleted:
            d = _lengths(self.net, self.t, e)
            a, b, _ = self.net.graph.edges[e]
            self.deleted[e] = d[self.s], {a:d[a], b:d[b]}
        opt, tails = self.deleted[e]
        if opt is None:
            return False
        tail = tails[u]
        return tail is None or not permits(length + tail, opt)

    def find(self, permits, fees, limit=None):
        """Lexicographic label setting. A None fee forbids paying for a link.

        Settled labels at u arrive in nondecreasing price order. A later
        one is useful only if it improves time. Earlier departure can only
        make a deadline easier. Every settled prefix is therefore simple.
        """
        g, s, t = self.net.graph, self.s, self.t
        best = [inf] * g.n
        records = []
        heap = [(0, 0, s, -1, -1)]
        while heap:
            money, d, u, prev, edge = heappop(heap)
            if d >= best[u]:
                continue
            if u == t:
                path = []
                while prev != -1:
                    path.append(edge)
                    prev, edge = records[prev]
                return tuple(reversed(path))
            best[u] = d
            idx = len(records)
            records.append((prev, edge))
            for v, w, e in self.net.out[u]:
                nd = d + w
                tail = self.clear[v]
                if nd >= best[v] or tail is None or not permits(nd + tail, self.clear[s]):
                    continue
                charged = fees[e] if self.late(u, e, d, permits) else 0
                if charged is None or limit is not None and money + charged > limit:
                    continue
                heappush(heap, (money + charged, nd, v, idx, e))
        return None

    def make(self, path, ratio):
        u, length, queries = self.s, 0, []
        allows = self.permits(ratio)
        if path is None:
            raise RuntimeError("no route despite unbounded checks")
        for e in path:
            if self.late(u, e, length, allows):
                queries.append(e)
            length += self.net.graph.edges[e][2]
            u = self.net.graph.other(e, u)
        return Plan(self.net, self.s, self.t, ratio, self.extra, path, tuple(queries),
                    sum(self.prices[e] for e in queries), length)

    def approximate(self, ratio, epsilon):
        permits = self.permits(ratio)
        def capped(b):
            return self.find(permits, [0 if q <= b else None for q in self.prices])
        zero = capped(0)
        if zero is not None:
            return self.make(zero, ratio)
        values = sorted({q for q in self.prices if q > 0})
        lo, hi = -1, len(values)-1
        while hi-lo > 1:
            mid = (lo+hi)//2
            if capped(values[mid]) is None:
                lo = mid
            else:
                hi = mid
        # The bottleneck b obeys b <= OPT <= (n-1)*b. A doubling
        # guess G in (OPT/2, OPT] gives loss at most epsilon*OPT.
        b = guess = values[hi]
        p = self.net.graph.n - 1
        limit = (2*p) // epsilon
        candidates = []
        while guess <= p*b:
            unit = epsilon * guess / p
            path = self.find(permits, [q // unit for q in self.prices], limit)
            if path is not None:
                candidates.append(self.make(path, ratio))
            guess *= 2
        return min(candidates, key=lambda r:(r.cost, r.length))


def build(net, s, t, *, ratio=2, extra=0, prices=None, epsilon=None):
    """Choose a path and its predeparture checks for a hard per-world cap.

    The cap is ratio times that world's informed distance plus extra.
    prices defaults to one per link. A zero-price query is still executed.
    If supplied, epsilon only approximates the minimum total query price.
    """
    if type(ratio) not in (int, Fraction) or ratio < 1:
        raise ValueError("expected an exact ratio of at least one")
    ratio = Fraction(ratio)
    data = _Profile(net, s, t, extra, prices)
    if epsilon is not None:
        if type(epsilon) not in (int, Fraction) or not 0 < epsilon <= 1:
            raise ValueError("expected exact epsilon in (0,1]")
        return data.approximate(ratio, Fraction(epsilon))
    return data.make(data.find(data.permits(ratio), data.prices), ratio)


def optimize_ratio(net, s, t, limit, *, extra=0):
    """Return the least achievable ratio with at most limit unit checks.

    Simulate the decision algorithm immediately below the unknown optimum.
    All ratio-dependent comparisons are of the form 'ratio >= r'. Such a
    comparison holds just below the optimum exactly if r is infeasible.
    """
    if not _nonnegative(limit):
        raise ValueError("expected a nonnegative integer limit")
    data = _Profile(net, s, t, extra, None)
    def decide(ratio):
        return data.find(data.permits(ratio), data.prices, limit)
    low = Fraction(1)
    path = decide(low)
    if path is not None:
        return data.make(path, low)
    if data.find(lambda cost, opt: True, data.prices, limit) is None:
        return None
    high = None
    def below(cost, opt):
        nonlocal low, high
        threshold = Fraction(cost - extra, opt)
        if threshold <= low:
            return True
        if high is not None and threshold >= high:
            return False
        if decide(threshold) is None:
            low = threshold
            return True
        high = threshold
        return False
    if data.find(below, data.prices, limit) is not None or high is None:
        raise RuntimeError("parametric search failed to locate the breakpoint")
    return data.make(decide(high), high)


def travel(net, s, t, local, step, check, *, plan=None):
    """Execute a plan using endpoint disclosures and truthful status queries."""
    g = net.graph
    g.validate_vertex(s)
    g.validate_vertex(t)
    if plan is None:
        plan = build(net, s, t)
    elif not isinstance(plan, Plan) or plan.net is not net or (plan.s, plan.t) != (s, t):
        raise ValueError("plan is for a different map or trip")
    opened, closed = set(), set()
    pos, total, route = s, 0, iter(plan.path)
    recovered = False
    while pos != t:
        _observe(g, pos, local, opened, closed)
        if total == 0 and not closed:
            for e in plan.queries:
                if not _query(e, check, opened, closed):
                    break
        if len(closed) > 1:
            raise ValueError("more than one closure")
        if closed and not recovered:
            d, parent = _search(net, pos, t, closed=closed)
            if t not in d:
                raise ValueError("unreachable destination after disclosure")
            route = iter(_backward(pos, t, parent))
            recovered = True
        e = next(route, None)
        if e not in opened or not any(a == e for _,_,a in net.out[pos]):
            raise ValueError("invalid step")
        step(e)
        total += g.edges[e][2]
        pos = g.other(e, pos)
    return total
