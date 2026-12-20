"""Exact zero-sum games for the tied route groups in paper/parallel.tex.

The simplex dictionary and generation of orders are exact reference methods.
The polynomial size of some manuscript LPs is not a runtime claim for simplex.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from math import comb


def require(ok,reason):
    if not ok:
        raise ValueError(reason)


def number(x):
    require(type(x) in (int,F) and x>=0,"need an exact nonnegative rational")
    return F(x)


@dataclass(frozen=True)
class Equilibrium:
    value: F
    minimizer: tuple
    maximizer: tuple


@dataclass(frozen=True)
class Law:
    value: F
    orders: tuple  # (type word, probability)
    worlds: tuple  # (failure counts, probability)


def array(data):
    rows=tuple(tuple(map(number,r)) for r in data)
    require(rows and rows[0] and all(len(row)==len(rows[0]) for row in rows),
            "matrix must be nonempty and rectangular")
    return rows


def verify_matrix(data,answer):
    rows=array(data)
    value=number(answer.value)
    p=tuple(map(number,answer.minimizer))
    q=tuple(map(number,answer.maximizer))
    require(len(p)==len(rows) and len(q)==len(rows[0]) and sum(p)==sum(q)==1,
            "invalid distributions")
    def dot(prob,items):
        return sum((x*y for x,y in zip(prob,items,strict=True) if x),F(0))
    require(max(dot(p,col) for col in zip(*rows))==value==
            min(dot(q,row) for row in rows),"mismatched primal and dual guarantees")


def matrix(data):
    """Minimize over rows, maximize over columns. Both witnesses are checked."""
    rows=array(data)
    r,d=len(rows[0]),len(rows)
    # Maximize sum y with transpose(A+1)y <= 1. The slacks give a feasible start.
    # basic = rhs - T * nonbasic. Last row stores reduced costs.
    T=[[w+1 for w in row]+[F(1)] for row in zip(*rows)]+[[F(1)]*d+[F(0)]]
    basic,free=list(range(d,d+r)),list(range(d))
    while True:
        # Bland's pivot rule on the variable IDs, including slacks.
        col=min((j for j in range(d) if T[r][j]>0),key=free.__getitem__,default=None)
        if col is None:
            break
        i=min((h for h in range(r) if T[h][col]>0),
              key=lambda h:(T[h][-1]/T[h][col],basic[h]))
        pivot=T[i][col]
        T[i][col]=F(1)
        row=T[i]=[a/pivot for a in T[i]]
        for h,old in enumerate(T):
            if h==i or not old[col]:
                continue
            v=old[col]
            old[col]=F(0)
            for j,x in enumerate(row):
                if x:
                    old[j]-=v*x
        basic[i],free[col]=free[col],basic[i]
    x,y=[F(0)]*r,[F(0)]*d
    for i,b in enumerate(basic):
        if b<d:
            y[b]=T[i][-1]
    for i,b in enumerate(free):
        if b>=d:
            x[b-d]=-T[r][i]
    total=sum(y)
    require(total==sum(x) and total>0,"invalid game normalization")
    answer=Equilibrium(1/total-1,tuple(a/total for a in y),tuple(a/total for a in x))
    verify_matrix(rows,answer)
    return answer


def parameters(q,h,counts):
    q,h=tuple(map(number,q)),tuple(map(number,h))
    require(q and len(q)==len(h)==len(counts) and
            all(a<=b for a,b in zip(h,q)) and
            all(type(m) is int and m>0 for m in counts),"invalid row costs or sizes")
    return q,h,tuple(counts)


def type_game(q,h,counts,cap):
    """Price a type-count flow by generating orders against the current dual.

    q is the price of an open row and h the expected price of a failed row.
    Only the last two possible count levels can be worst. The physical
    feasibility test still considers *all* failure levels.
    """
    q,h,counts=parameters(q,h,counts)
    require(type(cap) is int and cap>=0,"invalid failure cap")
    n=sum(counts)
    d=len(counts)
    depth=min(n,cap)
    empty=(0,)*d
    levels=[{empty}]
    arcs={}
    for _ in range(depth):
        nxt=set()
        for s in sorted(levels[-1]):
            moves={}
            for i,count in enumerate(counts):
                if s[i]<count:
                    child=s[:i]+(s[i]+1,)+s[i+1:]
                    moves[i]=child
                    nxt.add(child)
            arcs[s]=moves
        levels.append(nxt)
    bad=tuple(sorted(f for level in levels[max(depth-1,0):] for f in level if sum(f)<n))

    @cache
    def charges(s,i):
        # Unconditional expected payment on a particular arc of a given word.
        # A zero prefix probability means this query cannot be reached.
        remaining=counts[i]-s[i]
        denom=1
        for m,v in zip(counts,s):
            denom*=comb(m,v)
        result=[]
        for f in bad:
            numerator=1
            for a,v in zip(f,s):
                numerator*=comb(a,v)
            result.append(F(numerator,denom*remaining)*
                          ((f[i]-s[i])*h[i]+(counts[i]-f[i])*q[i]))
        return tuple(result)

    def finish(prefix,s):
        return prefix+tuple(i for i in range(d) for _ in range(counts[i]-s[i]))

    def price(order):
        row=[F(0)]*len(bad)
        s=empty
        for i in order[:depth]:
            row=[x+y for x,y in zip(row,charges(s,i))]
            s=arcs[s][i]
        return row

    orders=[finish((),empty)]
    payoffs=[price(orders[0])]
    while True:
        ans=matrix(payoffs)
        weights=[(i,mass) for i,mass in enumerate(ans.maximizer) if mass]
        # Shortest path in the acyclic type-count graph, including all words.
        costs={s:F(0) for s in levels[-1]}
        choose={}
        for level in reversed(levels[:-1]):
            for s in level:
                costs[s],choose[s]=min(
                    (costs[child]+sum(p*charges(s,i)[j] for j,p in weights),i)
                    for i,child in arcs[s].items())
        if costs[empty]==ans.value:
            return Law(ans.value,tuple((o,p) for o,p in zip(orders,ans.minimizer) if p),
                       tuple((bad[i],p) for i,p in weights))
        require(costs[empty]<ans.value,"inconsistent game dual")
        s=empty
        prefix=[]
        for _ in range(depth):
            i=choose[s]
            prefix.append(i)
            s=arcs[s][i]
        word=finish(tuple(prefix),s)
        require(word not in orders,"non-improving pricing step")
        orders.append(word)
        payoffs.append(price(word))
