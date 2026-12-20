"""Exactly two-competitive with a promise of at most one permanent closure.

See paper/one-blockage.tex. The planner sees only the public undirected map.
All cost comparisons use integer units of 1/graph.scale. Probabilities and
relative excess lengths are exact Fractions, including the fixed point.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations

from .graph import Graph, shortest


ZERO = Fraction(0)
HALF = Fraction(1, 2)


@dataclass(frozen=True)
class Group:
    delta: Fraction
    v: Fraction


@dataclass(frozen=True)
class Plan:
    graph: Graph
    s: int
    t: int
    paths: tuple
    groups: tuple
    x: Fraction
    bits: int
    counts: tuple

    def pick(self, draw):
        """Map one uniform bits-wide integer to a tuple of physical edge IDs."""
        if type(draw) is not int or not 0 <= draw < (1 << self.bits):
            raise ValueError("invalid draw")
        for path, weight in zip(self.paths, self.counts):
            if draw < weight:
                return path
            draw -= weight
        raise ValueError("incomplete plan")


def _replacement(graph, s, path, index, cut, route):
    """Canonicalize a shortest replacement around path[cut]."""
    u = s
    departure = left = 0
    for k, e in enumerate(route):
        u = graph.other(e, u)
        if u in index:
            if index[u] > cut:
                return path[:left] + tuple(route[departure:k + 1]) + path[index[u]:]
            departure, left = k + 1, index[u]
    raise RuntimeError("replacement missed the destination")


def _alternatives(graph, s, t, path, length):
    index = {s: 0}
    u = s
    for k, e in enumerate(path):
        u = graph.other(e, u)
        index[u] = k + 1
    paths = [path]
    groups = []
    prefix = 0
    u = s
    for k, e in enumerate(path):
        # Only late edges can be active.
        if 2 * prefix > length:
            labels = shortest(graph, t, {e})
            if s in labels.dist:
                d = labels.dist[s]
                excess = prefix + labels.dist[u] - length - d
                if excess > 0:
                    delta = Fraction(d - length, length)
                    v = Fraction(excess, length)
                    route = _replacement(graph, s, path, index, k, labels.up(s))
                    if groups and groups[-1].delta == delta:
                        # Use the last bypass and the largest witness.
                        groups[-1] = Group(delta, max(v, groups[-1].v))
                        paths[-1] = route
                    else:
                        groups.append(Group(delta, v))
                        paths.append(route)
        prefix += graph.edges[e][2]
        u = graph.other(e, u)
    return tuple(groups), tuple(paths)


def _masses(groups, x):
    tail = ZERO
    out = []
    for g in reversed(groups):
        updated = max(tail, (x + g.v - g.delta) / (1 + g.delta + g.v))
        out.append(updated - tail)
        tail = updated
    return (1 - tail, *reversed(out))


def _fixed_point(groups):
    """Bracket a root using all line intersections, then interpolate exactly."""
    def diff(x):
        p = _masses(groups, x)
        return sum((q * g.delta for q, g in zip(p[1:], groups)), ZERO) - x

    start = diff(ZERO)
    if not start:
        return ZERO
    lines = [(ZERO, ZERO)]
    for g in groups:
        slope = 1 / (1 + g.delta + g.v)
        lines.append((slope, slope * (g.v - g.delta)))
    points = {ZERO, HALF}
    for (a, b), (c, d) in combinations(lines, 2):
        if a != c:
            p = (d - b) / (a - c)
            if ZERO < p < HALF:
                points.add(p)
    points = sorted(points)
    lo, hi = 0, len(points) - 1
    left, right = start, diff(HALF)
    if right >= 0:
        raise RuntimeError("missing upper bracket")
    while hi - lo > 1:
        mid = (hi + lo) // 2
        value = diff(points[mid])
        if not value:
            return points[mid]
        if value > 0:
            lo, left = mid, value
        else:
            hi, right = mid, value
    return points[lo] + (points[hi] - points[lo]) * left / (left - right)


def _costs(graph, s, t, paths):
    """Generate (optimum, cost per path) for each relevant feasible scenario.

    Failure of an edge outside the union is equivalent to the no-failure case.
    Entries for a hit contain the cost to its tail and a shortest recovery.
    """
    hits = {}
    planned = []
    for i, path in enumerate(paths):
        u, total = s, 0
        for e in path:
            hits.setdefault(e, []).append((i, u, total))
            total += graph.edges[e][2]
            u = graph.other(e, u)
        planned.append(total)
    yield planned[0], planned
    for e, occurrences in hits.items():
        dist = shortest(graph, t, {e}).dist
        if s in dist:
            costs = planned.copy()
            for i, u, total in occurrences:
                costs[i] = total + dist[u]
            yield dist[s], costs


def _dyadic(graph, s, t, groups, paths, x):
    if x == 0:
        # Only one zero-excess group is possible. Later groups have zero mass.
        use = int(bool(groups) and groups[0].delta == 0)
        return use, (1,) + ((1,) if use else ()) + (0,) * (len(groups) - use)
    p, q = _masses(groups, x), _masses(groups, HALF)
    cap = Fraction(1)
    bound = 0
    constraints = []
    for opt, costs in _costs(graph, s, t, paths):
        bound = max(bound, max(costs))
        slack = 2 * opt - sum(c * r for c, r in zip(costs, p))
        change = sum(c * (b - a) for c, a, b in zip(costs, p, q))
        if change > 0:
            cap = min(cap, slack / change)
        constraints.append((slack, change))
    mix = cap / 2
    margin = min(a - mix * b for a, b in constraints)
    if mix <= 0 or margin <= 0:
        raise RuntimeError("missing strict slack")
    # Smallest B with m*C/2^B strictly below the computed margin.
    bits = (len(groups) * bound // margin).bit_length()
    size = 1 << bits
    counts = tuple(int(size * (a + mix * (b - a))) for a, b in zip(p[1:], q[1:]))
    return bits, (size - sum(counts), *counts)


def build(graph, s, t):
    """Construct the distribution without accessing the hidden blocked set."""
    graph.validate_vertex(s)
    graph.validate_vertex(t)
    base = shortest(graph, t, (), stop=s)
    if s not in base.dist:
        raise ValueError("unreachable destination")
    path = tuple(base.up(s))
    groups, paths = _alternatives(graph, s, t, path, base.dist[s])
    x = _fixed_point(groups)
    bits, counts = _dyadic(graph, s, t, groups, paths, x)
    return Plan(graph, s, t, paths, groups, x, bits, counts)


def navigate(graph, s, t, attempt, *, bitsource, plan=None):
    """Follow one plan, using only endpoint attempts, then recover on a hit.

    bitsource(n) supplies a uniform integer in [0, 2**n). Supply a plan
    returned by build for this unchanged map and ordered pair, or omit it.
    """
    graph.validate_vertex(s)
    graph.validate_vertex(t)
    if plan is None:
        plan = build(graph, s, t)
    elif not isinstance(plan, Plan) or plan.graph is not graph or (plan.s, plan.t) != (s, t):
        raise ValueError("plan is for a different map or trip")
    u = s
    for e in plan.pick(bitsource(plan.bits) if plan.bits else 0):
        if attempt(e):
            u = graph.other(e, u)
            continue
        labels = shortest(graph, t, {e}, stop=u)
        for step in labels.up(u):
            if not attempt(step):
                raise ValueError("more than one blockage")
        return
