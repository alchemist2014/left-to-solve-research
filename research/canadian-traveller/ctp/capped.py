"""Bounded physical detours on mixed networks with truthful status checks.

Any fixed closure pattern is allowed if some s-to-t route survives. The
planner can favor reversible roads. The guarantee always uses real lengths.
See experiments/DISTANCE_CAPS.md for the exact tie and cutoff conventions.
"""
from fractions import Fraction
from heapq import heappop, heappush
from math import inf

from .certified import Plan
from .guarantee import _backward, _observe, _query


SCALES = (1,2,3,8,16)


class Labels:
    """Distances from {s,t} in the auxiliary graph of known recoveries.

    Only store finite labels. The opened set is live. On a new closure,
    construct another Plan and rebuild from scratch with all verified links.
    """
    def __init__(self,plan,s,opened):
        plan.net.graph.validate_vertex(s)
        if plan.parent[s]<0:
            raise ValueError("no feasible completion")
        self.plan,self.opened = plan,opened
        _,self.h = plan.multiplied(1)
        self.delta = {s:0,plan.t:0}
        self.refresh(self.delta)

    def refresh(self,touched):
        """Revisit endpoints of new open links, then propagate improvements."""
        delta,h,opened = self.delta,self.h,self.opened
        incoming,parent = self.plan.net.incoming,self.plan.parent
        queue = []
        for x in touched:
            if x in delta:
                heappush(queue,(delta[x],x))
        while queue:
            d,y = heappop(queue)
            if d != delta[y]:
                continue
            p = parent[y]
            if d < delta.get(p,inf):
                delta[p] = d
                heappush(queue,(d,p))
            for x,w,e in incoming[y]:
                if e in opened:
                    nd = d+w+h[y]-h[x]
                    if nd < delta.get(x,inf):
                        delta[x] = nd
                        heappush(queue,(nd,x))

    def fits(self,x,budget):
        return x in self.delta and (budget is None or self.h[x]+self.delta[x]<=budget)


def _select(labels,u,available,soft,scales):
    """A fixed tree, chosen once per epoch. The plain one always fits."""
    plan,h = labels.plan,labels.h
    g = plan.net.graph
    ceiling = (soft.numerator*h[u])//soft.denominator
    if available is not None:
        ceiling = min(ceiling,available)
    for scale in reversed(scales):
        pred,_ = plan.multiplied(scale)
        d,x = 0,u
        while x!=plan.t and d<=ceiling:
            e = pred[x]
            d += g.edges[e][2]
            x = g.other(e,x)
        if d<=ceiling:
            return scale,pred
    raise AssertionError("no plan fits despite current certificate")


def _planned(labels,pred,x,remaining):
    g = labels.plan.net.graph
    route,q,d = [],0,0
    while not labels.fits(x,_less(remaining,d)):
        e = pred[x]
        if e is None:
            raise AssertionError("no qualifying planned prefix")
        q += e not in labels.opened
        d += g.edges[e][2]
        route.append(e)
        x = g.other(e,x)
    return (q,d),route


def _less(budget,d):
    return None if budget is None else budget-d


def _search(labels,v,remaining,limit):
    """Single-label search, with a safe physical-length pruning test.

    This may miss a preferable path to a qualifying vertex when the length
    constraint binds. It is used together with a guaranteed planned prefix.
    """
    net,closed,opened = labels.plan.net,labels.plan.closed,labels.opened
    h = labels.h
    best,parent,queue = {v:(0,0)},{},[(0,0,v)]
    while limit and queue:
        q,d,x = heappop(queue)
        if best[x] != (q,d):
            continue
        limit -= 1
        if labels.fits(x,_less(remaining,d)):
            return (q,d),_backward(v,x,parent)
        for y,w,e in net.out[x]:
            if e in closed or h[y]==inf:
                continue
            nd = d+w
            if remaining is not None and nd+h[y]>remaining:
                continue
            key = q+(e not in opened),nd
            if y not in best or key<best[y]:
                parent[y],best[y] = (x,e),key
                heappush(queue,(*key,y))
    return None


def _witness(labels,pred,v,remaining,limit,stats):
    stats["searches"] += 1
    alternative = _search(labels,v,remaining,limit)
    fallback = _planned(labels,pred,v,remaining)
    if alternative is not None and alternative[0]<=fallback[0]:
        return alternative[1]
    stats["planned"] += 1
    stats["cutoffs"] += alternative is None
    return fallback[1]


def _validate(cap,soft,scales,limit):
    if cap is not None and (type(cap) not in (Fraction,int) or cap<1):
        raise ValueError("cap must be None or an exact factor of at least one")
    if type(soft) not in (Fraction,int) or soft<1:
        raise ValueError("planning factor must be exact and at least one")
    if (type(scales) is not tuple or not scales or scales[0]!=1 or
            any(type(x) is not int or x not in SCALES for x in scales) or
            any(a>=b for a,b in zip(scales,scales[1:]))):
        raise ValueError("use an increasing tuple of allowed scales starting at one")
    if type(limit) is not int or limit<0:
        raise ValueError("expected a nonnegative integer search limit")


def travel(net,s,t,local,step,check,*,cap=2,soft=Fraction(5,4),scales=SCALES,
           plans=None,search_limit=65536,stats=None):
    """Travel under a multiplicative bound on real length, or arrival only.

    cap=None enforces only arrival. The soft factor filters planned physical
    lengths at each replan. It makes no separate promise at the destination.
    The optional plans callback may share trees for the same known closures.
    """
    g = net.graph
    g.validate_vertex(s)
    g.validate_vertex(t)
    _validate(cap,soft,scales,search_limit)
    if stats is None:
        stats = {}
    stats.update(plans=[],searches=0,cutoffs=0,planned=0)
    opened,closed = set(),set()
    u,spent,plan = s,0,None
    while u!=t:
        _observe(g,u,local,opened,closed)
        if plan is None or len(closed)!=len(plan.closed):
            plan = Plan(net,t,closed) if plans is None else plans(frozenset(closed))
            if plan.net is not net or plan.t!=t or plan.closed!=closed:
                raise ValueError("incorrect plan")
            labels = Labels(plan,s,opened)
            bound = None if cap is None else (cap.numerator*labels.h[s])//cap.denominator
            if not labels.fits(u,_less(bound,spent)):
                raise AssertionError("certificate lost after a new observation")
            factor,pred = _select(labels,u,_less(bound,spent),soft,scales)
            stats["plans"].append(factor)
        else:
            labels.refresh({u}.union(x for x,_,_ in g.adj[u]))
        e = pred[u]
        v,cost = g.other(e,u),spent+g.edges[e][2]
        remaining = _less(bound,cost)
        if not labels.fits(v,remaining):
            touched = set()
            for a in _witness(labels,pred,v,remaining,search_limit,stats):
                if a not in opened:
                    if not _query(a,check,opened,closed):
                        break
                    touched.update(g.edges[a][:2])
            if len(closed)!=len(plan.closed):
                continue
            labels.refresh(touched)
        if e not in opened or not labels.fits(v,remaining):
            raise AssertionError("uncertified move")
        step(e)
        u,spent = v,cost
    return spent
