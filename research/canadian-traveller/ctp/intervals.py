"""Perfect reports of status on one interval of an uninterrupted chain.

Lengths and caps use the same integer units. A lone segment is always
eligible. All raw travel, reversal and failure tests stay in fast_deadline.
The returned query groups give the individual IDs in traversal order.
"""
from array import array
from itertools import groupby
from math import inf
from typing import NamedTuple

from .fast_deadline import Target


class Plan(NamedTuple):
    path: tuple
    queries: tuple
    length: int


def _limit(cap):
    if cap is not None and (type(cap) is not int or cap<=0):
        raise ValueError("expected a positive integer range or None")


def cover_prices(weights,cap):
    """Index by suffix size. Compute all minimum unit prices in linear time."""
    _limit(cap)
    n=len(weights)
    if any(type(w) is not int or w<=0 for w in weights):
        raise ValueError("invalid segment length")
    if cap is None:
        return (0,)+(1,)*n
    # From i, buy the longest possible first report. Its exclusive end
    # can only decrease as i moves left. Every shorter first report leaves
    # a superset of the same suffix still to be covered.
    prices=[0]
    end,total=n,0
    for i in range(n-1,-1,-1):
        total+=weights[i]
        while end>i+1 and total>cap:
            end-=1
            total-=weights[end]
        prices.append(1+prices[n-end])
    return tuple(prices)


def groups(ids,lengths,cap):
    """Canonical partition from the first required position to the last."""
    _limit(cap)
    start=total=0
    for i,e in enumerate(ids):
        size=lengths[e]
        if i>start and cap is not None and total+size>cap:
            yield tuple(ids[start:i])
            start,total=i,0
        total+=size
    if ids:
        yield tuple(ids[start:])


class Reports:
    """Reusable range prices for each direction on the original segment map."""
    def __init__(self,roads,lengths,cap):
        _limit(cap)
        if roads is None or len(lengths)!=roads.describe()["raw_edges"]:
            raise ValueError("length table does not match the segment map")
        self.lengths=tuple(lengths)
        self.cap,self.roads=cap,roads
        self.owner=array("i",[-1])*len(lengths)
        self.fees=[]
        for e,chain in enumerate(roads.chains):
            cm=tuple(self.lengths[j] for j in chain)
            if sum(cm)!=roads.net.graph.edges[e][2]:
                raise ValueError("chain length mismatch")
            for j in chain:
                if self.owner[j]!=-1:
                    raise ValueError("segment appears on more than one chain")
                self.owner[j]=e
            self.fees.append((cover_prices(cm,cap),cover_prices(cm[::-1],cap)))

    def fee(self,u,e,count):
        return self.fees[e][self.roads.net.graph.edges[e][1]==u][count]

    def queries(self,paid):
        # The clear path is simple. Its paid segments within one chain
        # are consecutive and form the physical late suffix.
        for e,ids in groupby(paid,self.owner.__getitem__):
            if e<0:
                raise ValueError("unmapped query position")
            yield from groups(tuple(ids),self.lengths,self.cap)


class IntervalIndex:
    """Reprice all target lower bounds without changing replacement lengths."""
    def __init__(self,raw,reports):
        if raw.roads is not reports.roads:
            raise ValueError("report layout mismatch")
        self.raw,self.reports=raw,reports
        self.t,self.d,self.out=raw.t,raw.d,raw.out
        self.incoming=[[(u,w,e,reports.fee(u,e,q)) for u,w,e,q in steps]
                       for steps in raw.incoming]
        self.minimum,self.cheap=Target._potential(self,0)
        self.guides={k:Target._potential(self,k) for k in raw.guides}


class IntervalProblem:
    """Adapter for frontier.choices. The underlying problem counts positions."""
    def __init__(self,raw,index):
        if raw.index is not index.raw:
            raise ValueError("target mismatch")
        self.raw,self.index=raw,index
        self.base,self.s,self.t,self.D=raw.base,raw.s,raw.t,raw.D
        self._validate=raw._validate
        self.searches=self.settled=0
        self.mandatory=0
        # Every compulsory chain is used in the same direction by every
        # simple path. Artificial charges enter queue keys, never query lists.
        u=self.s
        for e in self.base:
            if raw.delta[e]==inf:
                self.mandatory+=index.reports.fee(u,e,raw.index.width(e))
            u=raw.index.parent[u]

    def _count(self,u,e,z,g):
        return self.index.reports.fee(u,e,self.raw._count(u,e,z,g))

    def evaluate(self,path,g):
        route,paid,length=self.raw.evaluate(path,g)
        return Plan(route,tuple(self.index.reports.queries(paid)),length)
