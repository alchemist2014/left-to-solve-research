"""Exact one-failure risk and query-cost tradeoff. See paper/one-way.tex."""
from fractions import Fraction
from typing import NamedTuple

from .mandatory import Forecast


def validate_exposure(a,b):
    if type(a) is not int or type(b) is not int or a<0 or b<1:
        raise ValueError("invalid nonnegative rational multiplier")


def exposure_tree(info, a, b):
    """Minimize distance plus a/b times critical length, using only integers."""
    validate_exposure(a,b)
    key = ("length",a,b)
    if key not in info.trees:
        info.trees[key] = info.weighted_tree(lambda e,w: a*w,b)
    return info.trees[key]


class Plan(NamedTuple):
    path: tuple
    queries: tuple
    at_risk: tuple
    distance: int
    query_cost: int | Fraction
    loss: int | Fraction

    @property
    def value(self):
        return self.distance + self.query_cost + self.loss


def plan(net,s,t,losses,prices=None, *, forecast=None):
    """Optimal clear path, advance checks and links posing a stranding risk.

    losses[e] = non-arrival loss times the probability only link e is closed.
    prices[e] is the cost of querying e, or None for unavailable. All costs
    use the graph's internal units. Query the listed links at s before moving,
    stopping on the first closure. Follow the path until a failure is known,
    then take a shortest surviving continuation when one exists.
    """
    g = net.graph
    g.validate_vertex(s)
    g.validate_vertex(t)
    m = len(g.edges)
    losses = tuple(losses)
    prices = (None,)*m if prices is None else tuple(prices)
    if len(losses)!=m or len(prices)!=m:
        raise ValueError("one loss and query price per physical link")

    def valid(x):
        return type(x) in (int,Fraction) and x>=0
    if not all(map(valid,losses)) or not all(x is None or valid(x) for x in prices):
        raise ValueError("losses and available prices must be nonnegative rational costs")
    info = Forecast(net,t,()) if forecast is None else forecast
    if info.known or info.net is not net or info.t!=t or not info.reachable(s):
        raise ValueError("expected a clear graph with a route")
    required = set(info.mandatory(s))
    if any(losses[e] for e in required):
        raise ValueError("failure probability contradicts the open-route promise")

    def buy(e):
        return prices[e] is not None and prices[e] < losses[e]
    pred = info.weighted_tree(lambda e,w: prices[e] if buy(e) else losses[e])
    u, distance = s, 0
    path, queries, hazards = [], [], []
    while u != t:
        e = pred[u]
        path.append(e)
        distance += g.edges[e][2]
        if info.critical[u]==e and e not in required:
            (queries if buy(e) else hazards).append(e)
        u = g.other(e,u)
    return Plan(tuple(path), tuple(queries), tuple(hazards), distance,
                sum(prices[e] for e in queries), sum(losses[e] for e in hazards))
