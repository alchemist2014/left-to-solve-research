"""Exact single-closure tradeoff on mixed road networks with unit checks.

The index treats a link as one status unless given a chain map. In that
case every underlying segment is a distinct possible deletion and check.
The route is reported as macro IDs and its checks as original segment IDs.
All lengths are exact internal integers.
"""
from array import array
from bisect import bisect_right
from fractions import Fraction
from heapq import heappop, heappush
from math import inf
from typing import NamedTuple

from .mandatory import intervals


class Choice(NamedTuple):
    path: tuple
    queries: tuple
    length: int


def _tree(adj, root):
    n = len(adj)
    d, parent, edge = [-1]*n, [-1]*n, [-1]*n
    d[root] = 0
    parent[root] = root
    heap, order = [(0,root)], []
    while heap:
        a,u = heappop(heap)
        if d[u]!=a:
            continue
        order.append(u)
        for v,w,e in adj[u]:
            x = a+w
            if d[v]<0 or x<d[v]:
                d[v],parent[v],edge[v] = x,u,e
                heappush(heap,(x,v))
    return d,parent,edge,order


class Source:
    """Forward distance and subtree index, independent of destination."""
    def __init__(self,net,s,*,compact=False):
        net.graph.validate_vertex(s)
        self.net,self.s = net,s
        d,parent,edge,order = _tree(net.out,s)
        tin,end = intervals(len(d),s,parent,order)
        self.d,self.edge,self.tin,self.end = d,edge,tin,end
        if compact:
            # Only a memory optimization. Python arithmetic remains exact.
            try:
                self.d = array("q",d)
                self.edge,self.tin,self.end = (array("i",a) for a in (edge,tin,end))
            except OverflowError:
                self.d,self.edge,self.tin,self.end = d,edge,tin,end


class Target:
    """A reverse shortest tree and its exact local deletion distances."""
    def __init__(self,net,t,sites,*,roads=None,scales=(50000,250000)):
        net.graph.validate_vertex(t)
        sites = frozenset(sites)
        for s in sites:
            net.graph.validate_vertex(s)
        if roads is not None and roads.net is not net:
            raise ValueError("chain map uses another network")
        scales = tuple(scales)
        if any(type(k) is not int or k<=0 for k in scales):
            raise ValueError("expected positive integer scales")
        self.net,self.t,self.sites,self.roads = net,t,sites,roads
        self.d,self.parent,self.edge,order = _tree(net.incoming,t)
        self.tin,self.end = intervals(len(self.d),t,self.parent,order)
        cuts = set(s for s in sites if self.d[s]>=0)
        for u in reversed(order[1:]):
            if u in cuts:
                cuts.add(self.parent[u])
        # For each arc, climb through marked ancestors of its tail, stopping
        # when the head is also inside. An exit on the failed link is omitted.
        self.boundary = {u:[] for u in cuts if u!=t}
        anchor = [-1]*len(self.d)
        self.incoming = [[] for _ in self.d]
        self.out = [[] for _ in self.d]
        self.local = [inf]*len(self.d)
        self.states = 0
        for u in order[1:]:
            j = anchor[u] = u if u in cuts else anchor[self.parent[u]]
            for v,w,e in net.out[u]:
                if self.d[v]<0:
                    continue
                reduced = w+self.d[v]-self.d[u]
                self.out[u].append((v,reduced,e))
                if e==self.edge[u]:
                    continue
                k = j
                while k>=0 and not self.tin[k]<=self.tin[v]<self.end[k]:
                    self.boundary[k].append((u,v,w))
                    k = anchor[self.parent[k]]
        for u in order[1:]:
            self.local[u] = self._gap(u)
            for v,r,e in self.out[u]:
                self.incoming[v].append((u,r,e,self.lower(u,e)))
        self.minimum,self.cheap = self._potential(0)
        self.guides = {k:self._potential(k) for k in scales}

    def _gap(self,u):
        """Reduced distance to the first exit from u's target-tree subtree."""
        lo,hi,failed = self.tin[u],self.end[u],self.edge[u]
        heap,best,known = [(0,u)],inf,{u:0}
        while heap:
            d,x = heappop(heap)
            if d>=best:
                break
            if d!=known[x]:
                continue
            self.states += 1
            for y,r,e in self.out[x]:
                nd = d+r
                if e==failed or nd>=best:
                    continue
                if not lo<=self.tin[y]<hi:
                    best = nd
                elif nd<known.get(y,inf):
                    known[y] = nd
                    heappush(heap,(nd,y))
        return best

    def width(self,e):
        return 1 if self.roads is None else len(self.roads.chains[e])

    def lower(self,u,e):
        """Minimum charge of a step, counting mandatory links for now."""
        if self.edge[u]==e and self.local[u]==inf:
            return self.width(e)
        if self.roads is None:
            return 0
        return self.width(e)-len(self.roads.offsets(e,u))

    def _potential(self,k):
        """k=0 minimizes required checks then excess. Otherwise price a
        check at k length units, for a lower bound on feasible suffixes.
        """
        d,arc = [None]*len(self.d),[-1]*len(self.d)
        d[self.t] = (0,0)
        heap = [(0,0,self.t)]
        while heap:
            a,b,u = heappop(heap)
            if d[u]!=(a,b):
                continue
            for v,w,e,q in self.incoming[u]:
                label = (a+q,b+w) if k==0 else (a+w+k*q,b+w)
                if d[v] is None or d[v]>label:
                    d[v],arc[v] = label,e
                    heappush(heap,(*label,v))
        return [a[0] if a is not None else None for a in d],arc

    def follow(self,u,tree):
        route = []
        while u!=self.t:
            e = tree[u]
            if e<0 or len(route)>=len(self.d):
                raise ValueError("incomplete or cyclic tree")
            route.append(e)
            u = self.net.graph.other(e,u)
        return tuple(route)

class Problem:
    """An ordered pair. No failure locations or incidence data are inputs."""
    def __init__(self,index,source):
        if source.net is not index.net or source.s not in index.sites:
            raise ValueError("source was not indexed")
        self.index,self.source = index,source
        self.s,self.t,self.net = source.s,index.t,index.net
        self.D = index.d[self.s]
        if self.D<0:
            raise ValueError("unreachable destination")
        self.fallbacks,self.searches,self.settled = 0,0,0
        self.delta = {}
        self.mandatory = 0
        self.base = index.follow(self.s,index.edge)
        u = self.s
        for e in self.base:
            loss = self.delta[e] = self._source_gap(u)
            if loss==inf:
                self.mandatory += index.width(e)
            u = index.parent[u]

    def _source_gap(self,u):
        """Optimum increase after closing the tree link at u.

        For a boundary arc a clear shortest approach from s supplies a
        lower bound. When that approach uses the failure, search backwards
        until a valid prefix is reached, paying nonnegative corrections.
        """
        I,source = self.index,self.source
        e,v = I.edge[u],I.parent[u]
        best = I.local[u]
        if best==0:
            return 0
        # A clear shortest approach can only use e in the tree direction.
        # Descendants of v in this forward tree are then the bad prefixes.
        bad = source.edge[v]==e
        left,right = source.tin[v],source.end[v]
        lo,hi = I.tin[u],I.end[u]
        queue,seen = [],{}
        for x,y,w in I.boundary[u]:
            if source.d[x]<0:
                continue
            a = source.d[x]+w+I.d[y]-self.D
            if a>=best:
                continue
            if bad and left<=source.tin[x]<right:
                if a<seen.get(x,inf):
                    seen[x] = a
                    heappush(queue,(a,x))
            else:
                best = a
        if queue and queue[0][0]<best:
            self.fallbacks += 1
        while queue:
            a,x = heappop(queue)
            if a>=best:
                break
            if seen[x]!=a:
                continue
            for p,w,f in self.net.incoming[x]:
                if f==e or not lo<=I.tin[p]<hi or source.d[p]<0:
                    continue
                b = a+source.d[p]+w-source.d[x]
                if b>=best:
                    continue
                if not left<=source.tin[p]<right:
                    best = b
                elif b<seen.get(p,inf):
                    seen[p] = b
                    heappush(queue,(b,p))
        return best

    def _count(self,u,e,z,g):
        """Artificial prices include all globally mandatory raw segments.

        Every simple path contains each exactly once, so their number is
        subtracted on output. z is the excess up to u against clear h.
        """
        I = self.index
        if g is None:
            return I.lower(u,e)
        loss = self.delta.get(e,0)
        gap = I.local[u] if I.edge[u]==e else 0
        if loss==inf or gap==inf:
            return I.width(e)
        slack = (g.numerator*(self.D+loss))//g.denominator - self.D - z - gap
        if I.roads is None:
            return int(slack<0)
        return I.width(e) - bisect_right(I.roads.offsets(e,u),slack//2)

    @staticmethod
    def _validate(g):
        if g is not None and (type(g) not in (int,Fraction) or g<1):
            raise ValueError("invalid ratio")

    def evaluate(self,path,g):
        """Recompute the actual ordered prechecks from any feasible path."""
        self._validate(g)
        path = tuple(path)
        I,u = self.index,self.s
        length,checks,seen = 0,[],{u}
        for e in path:
            self.net.graph.validate_edge(e)
            v,w = next(((v,w) for v,w,i in self.net.out[u] if i==e),(None,None))
            if v is None or v in seen or I.d[v]<0:
                raise ValueError("invalid route")
            seen.add(v)
            if self.delta.get(e)!=inf:
                q = self._count(u,e,length+I.d[u]-self.D,g)
                if q:
                    ids = (e,) if I.roads is None else I.roads.expand(e,u)
                    checks.extend(ids[-q:])
            length += w
            u = v
        if u!=self.t or g is not None and length>g*self.D:
            raise ValueError("route does not meet the bound")
        return Choice(tuple(path),tuple(checks),length)

    def _initial(self,g,extra,tree,cap):
        """Current witness cost in artificial queries and excess distance."""
        I,u = self.index,self.s
        z,q = 0,0
        for e in tree:
            q += self._count(u,e,z,g)
            v = self.net.graph.other(e,u)
            z += self.net.graph.edges[e][2]+I.d[v]-I.d[u]
            if z>cap or (q,z)>=extra:
                return extra,None
            u = v
        return (q,z),tree

    def best(self,g):
        """Minimum checks and then minimum clear length under ratio g.

        None asks for guaranteed arrival without a distance cap.
        """
        I,s = self.index,self.s
        self.settled = 0
        if g is None:
            return self.evaluate(I.follow(s,I.cheap),None)
        self._validate(g)
        cap = g.numerator*self.D//g.denominator-self.D
        best,route = self._initial(g,(inf,inf),self.base,cap)
        for tree in [I.cheap]+[a for _,a in I.guides.values()]:
            score,trial = self._initial(g,best,I.follow(s,tree),cap)
            if trial is not None:
                best,route = score,trial
        # At each vertex this heap order settles labels by money and then z.
        # A cheaper settled arrival with no larger z dominates permanently.
        queue = [(I.minimum[s],0,s,-1,-1)]
        known,records = {},[]
        self.searches += 1
        while queue:
            bound,z,u,parent,last = heappop(queue)
            if (bound,z)>=best:
                break
            if z>=known.get(u,inf):
                continue
            known[u] = z
            self.settled += 1
            spent = bound-I.minimum[u]
            if u==self.t:
                steps = []
                while parent!=-1:
                    steps.append(last)
                    parent,last = records[parent]
                route,best = tuple(reversed(steps)),(bound,z)
                break
            # If the best achievable check count cannot be improved, a
            # tie is still valuable only at a strictly shorter length.
            if any((spent+(values[u]+z-cap+k-1)//k,z)>=best
                   for k,(values,_) in I.guides.items()):
                continue
            idx = len(records)
            records.append((parent,last))
            for v,r,e in I.out[u]:
                new = z+r
                if new>cap or new>=known.get(v,inf):
                    continue
                lower = spent+I.minimum[v]+self._count(u,e,z,g)
                if (lower,new)<best:
                    heappush(queue,(lower,new,v,idx,e))
        result = self.evaluate(route,g)
        if (len(result.queries)+self.mandatory,result.length-self.D)!=best:
            raise AssertionError("witness price or length mismatch")
        return result
