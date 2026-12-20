"""Constructive mixture of at most n search orders when every row may fail."""
from bisect import bisect_right
from fractions import Fraction as F
from itertools import accumulate, combinations

from .parallel_game import Law, parameters, require


def _best(q,h,labels):
    order=sorted(labels,key=lambda i:(-q[i],i))
    w=z=F(0)
    score,end=F(0),0
    for j,i in enumerate(order,1):
        z+=h[i]*(q[i]+w)
        w+=h[i]
        if z>score*w:
            score,end=z/w,j
    return score,tuple(order[:end])


def prefix_bound(q,h):
    """Return the value and a maximizing set in O(n log n) arithmetic."""
    q,h,_=parameters(q,h,(1,)*len(q))
    require(min(h)>0,"remove free rows first")
    return _best(q,h,range(len(q)))


def _times(labels,h):
    w=F(0)
    v={}
    for i in labels:
        v[i]=w
        w+=h[i]
    return v


def _step(z,v,h):
    # New tight sets occur among prefixes of z - t v. Test each order
    # between line intersections, including tied orders at the endpoints.
    cuts={F(0),F(1)}
    for i,j in combinations(z,2):
        if v[i]!=v[j]:
            t=(z[i]-z[j])/(v[i]-v[j])
            if 0<t<1:
                cuts.add(t)
    points=sorted(cuts)
    cuts.update((a+b)/2 for a,b in zip(points,points[1:]))
    best=F(1)
    seen=set()
    for t in sorted(cuts):
        order=tuple(sorted(z,key=lambda i:(z[i]-t*v[i],i)))
        if order in seen:
            continue
        seen.add(order)
        a=b=w=F(0)
        for i in order:
            a+=h[i]*(z[i]-w)
            b+=h[i]*(v[i]-w)
            if b>0:
                best=min(best,a/b)
            w+=h[i]
    require(0<best<1,"failed to find a new tight set")
    return best


def _decompose(labels,h,z):
    left=F(1)
    for _ in labels:
        order=tuple(sorted(labels,key=lambda i:(z[i],i)))
        v=_times(order,h)
        if v==z:
            yield order,left
            return
        part=_step(z,v,h)
        yield order,part*left
        left*=1-part
        z={i:(z[i]-part*v[i])/(1-part) for i in labels}
    raise ArithmeticError("too many tight sets")


def mix(q,h):
    """Give the full policy and its dual supported on sole survivors."""
    q,h,_=parameters(q,h,(1,)*len(q))
    n=len(q)
    value,top=prefix_bound(q,h)
    W=sum(h[i] for i in top)
    worlds=tuple((tuple(int(j!=i) for j in range(n)),h[i]/W) for i in top)
    remaining=set(range(n))
    parts=[]
    cuts={F(0)}
    while remaining:
        score,labels=_best(q,h,remaining)
        z={i:score-q[i] for i in labels}
        words,masses=zip(*_decompose(labels,h,z))
        ends=tuple(accumulate(masses))
        require(ends[-1]==1,"unnormalized block")
        cuts.update(ends)
        parts.append((words,ends))
        remaining.difference_update(labels)

    # Every block uses the same uniform number. This keeps the support small.
    edges=sorted(cuts)
    orders=[]
    charges=[F(0)]*n
    for a,b in zip(edges,edges[1:]):
        order=tuple(i for words,ends in parts for i in words[bisect_right(ends,a)])
        times=_times(order,h)
        require(len(times)==n and len(order)==n,"incomplete order")
        for i in range(n):
            charges[i]+=(b-a)*(times[i]+q[i])
        orders.append((order,b-a))
    require(len(orders)<=n and max(charges)==value and all(charges[i]==value for i in top),
            "failed prefix equilibrium")
    return Law(value,tuple(orders),worlds)
