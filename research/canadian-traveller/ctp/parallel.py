"""Exact private policies for parallel s-to-t routes. See paper/parallel.tex.

Links are (route index, zero-based position). A successful traversal visits the
target once. The arbitrary-detour record game is for small instances. Special
cases include the exact one-failure formula and equal-length knapsack.
"""
from dataclasses import dataclass, field
from fractions import Fraction as F
from itertools import accumulate, groupby
from math import comb, gcd, lcm

from .parallel_game import Law, number, require, type_game
from .parallel_prefix import mix


@dataclass(frozen=True)
class Route:
    lengths: tuple
    prices: tuple | None = None
    reversible: tuple | None = None
    m: int = field(init=False)
    b: int = field(init=False)
    prefix: tuple = field(init=False,repr=False)
    fees: tuple = field(init=False,repr=False)
    length: F = field(init=False)
    full: F = field(init=False)
    hit: F = field(init=False)

    def __post_init__(self):
        lengths=tuple(map(number,self.lengths))
        m=len(lengths)
        require(m and min(lengths)>0,"need positive link lengths")
        prices=(F(1),)*m if self.prices is None else tuple(map(number,self.prices))
        rev=(True,)*m if self.reversible is None else tuple(self.reversible)
        require(len(prices)==len(rev)==m and all(type(x) is bool for x in rev),
                "need one price and reverse permission per link")
        b=next((i for i in range(m-1) if not rev[i]),m-1)
        prefix=tuple(accumulate(lengths,initial=F(0)))
        fees=tuple(accumulate(prices[:0:-1],initial=F(0)))[::-1]
        q=fees[0]
        h=(q*q+sum(x*x for x in prices[1:]))/(2*q) if q else F(0)
        for k,v in dict(lengths=lengths,prices=prices,reversible=rev,m=m,b=b,
                        prefix=prefix,fees=fees,length=prefix[-1],full=q,hit=h).items():
            object.__setattr__(self,k,v)


def _input(routes,k):
    rows=tuple(routes)
    require(rows and all(type(r) is Route for r in rows),"need a list of routes")
    require(type(k) is int and k>=0,"invalid physical closure cap")
    return rows,min(k,len(rows)-1)


@dataclass(frozen=True)
class Action:
    kind: str                # move, check, take
    route: int
    depth: int = 0
    yes: object = field(default=None,repr=False)
    no: object = field(default=None,repr=False)


@dataclass(frozen=True)
class Plan:
    rows: tuple
    k: int
    factor: F
    value: F
    root: Action


def _fixed(trials,reserve):
    action=Action("take",reserve)
    for i,h in reversed(trials):
        action=Action("check",i,yes=Action("take",i),no=action)
        if h:
            action=Action("move",i,h,yes=action)
    return action


def _equal(rows,cap,g):
    # One state per (chosen count, total check price). Keep the least
    # distance. At step i, counts also must be reachable with r-i rows left.
    r=len(rows)
    slack=(g-1)*rows[0].length
    layer={(0,F(0)):(F(0),None)}
    for i,row in enumerate(rows):
        nxt={}
        options=[(row.fees[h],2*row.prefix[h],h) for h in range(row.b+1)
                 if h==0 or row.fees[h]<row.fees[h-1]]
        for (count,cost),(length,trail) in layer.items():
            if count+r-i-1>=cap:
                nxt[count,cost]=(length,trail)
        for (count,cost),(length,trail) in layer.items():
            if count==cap:
                continue
            for charge,d,h in options:
                key=count+1,cost+charge
                if length+d<=slack and (key not in nxt or length+d<nxt[key][0]):
                    nxt[key]=(length+d,(i,h,trail))
        layer=nxt
    count,value=min(layer)
    require(count==cap,"missing knapsack terminal count")
    trail=layer[count,value][1]
    trials=[]
    while trail is not None:
        i,h,trail=trail
        trials.append((i,h))
    chosen={i for i,h in trials}
    return value,_fixed(trials,next(i for i in range(r) if i not in chosen))


def _records(rows,cap,g):
    """Latest allowable distance before each decision. Exponential in r."""
    r=len(rows)
    hidden=[q for x in rows for q in x.prices[1:]]
    den=lcm(*(q.denominator for q in hidden))
    step=F(gcd(*(int(q*den) for q in hidden)) or 1,den)
    charges=[[int(q/step) for q in x.fees] for x in rows]
    closed,clear=-1,-2

    def distance(x,i,depth):
        j,p=x
        return rows[i].prefix[depth]+(-p if j==i else p)

    def trial(budget):
        def solve(status,x,remaining):
            failed=status.count(closed)
            live=[i for i,d in enumerate(status) if d!=closed]
            unresolved=[i for i in live if status[i]!=clear]
            forced=next((i for i in unresolved if status[i]==rows[i].m-1),None)
            limit=g*min(rows[i].length for i in live)
            best=F(-1)
            action=None
            if forced is None or failed==cap:
                for i in live:
                    if status[i]==clear or failed==cap:
                        latest=limit-distance(x,i,rows[i].m)
                        if latest>=0 and latest>best:
                            best=latest
                            action=Action("take",i)
            # No action can improve on a stop that already matches the
            # fastest crossing in the completion with unseen links open.
            if failed==cap or (action is not None and
                     best==limit-min(distance(x,i,rows[i].m) for i in live)):
                return best,action

            def child(i,d):
                return status[:i]+(d,)+status[i+1:]

            for i in unresolved if forced is None else [forced]:
                depth=status[i]
                rest=remaining-charges[i][depth]
                if rest>=0:
                    good,a=yield child(i,clear),x,rest
                    bad,b=yield child(i,closed),x,rest
                    latest=min(good,bad)
                    if latest>=0 and latest>best:
                        best=latest
                        action=Action("check",i,yes=a,no=b)
                if forced is not None:
                    break
                for h in range(depth+1,rows[i].b+1):
                    cost=distance(x,i,h)
                    pos=(i,rows[i].prefix[h])
                    later,next_action=yield child(i,h),pos,remaining
                    if later>=cost and later-cost>best:
                        best=later-cost
                        action=Action("move",i,h,yes=next_action)
            return best,action
        # A long reversible chain can create more states on a single branch
        # than the Python recursion limit. Suspend at each unresolved child.
        start=((0,)*r,(-1,F(0)),budget)
        stack=[(start,solve(*start))]
        answers={}
        result=None
        while stack:
            key,frame=stack[-1]
            try:
                dependency=frame.send(result)
            except StopIteration as done:
                result=answers[key]=done.value
                stack.pop()
                continue
            result=answers.get(dependency)
            if result is None:
                stack.append((dependency,solve(*dependency)))
        return answers[start][1]

    lo,hi=-1,sum(a[0] for a in charges)
    answer=trial(hi)
    require(answer is not None,"checking all links should be feasible")
    while lo+1<hi:
        mid=(lo+hi)//2
        action=trial(mid)
        if action is None:
            lo=mid
        else:
            hi,answer=mid,action
    return hi*step,answer


def deterministic(routes,k,factor=1,*,general=False):
    """Minimum worst price with a hard bound in every admissible world."""
    rows,cap=_input(routes,k)
    g=number(factor)
    require(g>=1 and type(general) is bool,"invalid trip factor or mode")
    order=sorted(range(len(rows)),key=lambda i:(rows[i].length,rows[i].full,i))
    if general:
        price,action=_records(rows,cap,g)
    elif g==1 or not cap:
        price=sum((rows[i].full for i in order[:cap]),F(0))
        action=_fixed([(i,0) for i in order[:cap]],order[cap])
    elif cap==1:
        options=[]
        for i,row in enumerate(rows):
            if row.length>g*rows[order[0]].length:
                continue
            reserve=order[1] if i==order[0] else order[0]
            slack=(g-1)*rows[reserve].length
            depth=max(h for h in range(row.b+1) if 2*row.prefix[h]<=slack)
            options.append((row.fees[depth],i,depth,reserve))
        price,i,h,j=min(options)
        action=_fixed([(i,h)],j)
    elif rows[order[0]].length==rows[order[-1]].length:
        price,action=_equal(rows,cap,g)
    else:
        price,action=_records(rows,cap,g)
    return Plan(rows,k,g,price,action)


@dataclass(frozen=True)
class Group:
    types: tuple    # tuples of physical route labels, uniformly shuffled within type
    cap: int
    method: str
    law: Law


@dataclass(frozen=True)
class Search:
    rows: tuple
    k: int
    groups: tuple
    worst: int
    value: F


def _group(rows,ids,h):
    free=tuple(i for i in ids if not rows[i].full)
    paid=[i for i in ids if rows[i].full]
    if not h or len(free)>=h or not paid:
        labels=free+tuple(paid)
        order=tuple(range(len(labels)))
        law=Law(F(0),((order,F(1)),),(((0,)*len(order),F(1)),))
        return Group(tuple((i,) for i in labels),h,"free",law)
    cap=h-len(free)
    n=len(paid)
    buckets={}
    for i in paid:
        buckets.setdefault((rows[i].full,rows[i].hit),[]).append(i)
    types=tuple(tuple(v) for v in buckets.values())
    if len(types)==1:
        method="uniform"
        q,c=next(iter(buckets))
        def score(f):
            chance=F(1,comb(n,f)) if f==cap else F(0)
            return q*(1-chance)+f*c/(n-f+1)
        f=max({min(cap-1,n-1),min(cap,n-1)},key=lambda f:(score(f),f))
        law=Law(score(f),(((0,)*n,F(1)),),(((f,),F(1)),))
    elif cap==1:
        method="first"
        labels=sorted(paid,key=lambda i:(rows[i].full,i))
        types=tuple((i,) for i in labels)
        law=Law(rows[labels[0]].full,((tuple(range(n)),F(1)),),(((0,)*n,F(1)),))
    elif cap>=n:
        method="prefix"
        types=tuple((i,) for i in paid)
        law=mix(tuple(rows[i].full for i in paid),tuple(rows[i].hit for i in paid))
    else:
        method="flow"
        q,c=zip(*buckets)
        law=type_game(q,c,tuple(map(len,types)),cap)
    if free:
        label=len(types)
        types=types+(free,)
        law=Law(law.value,tuple(((label,)*len(free)+w,p) for w,p in law.orders),
                tuple((f+(len(free),),p) for f,p in law.worlds))
    return Group(types,h,method,law)


def randomized(routes,k):
    """Minimize the worst expected price under factor one. Exact rational law."""
    rows,cap=_input(routes,k)
    groups=[]
    shorter=0
    price=F(0)
    worst,value=0,F(-1)
    def length(i):
        return rows[i].length
    for _,items in groupby(sorted(range(len(rows)),key=length),length):
        ids=tuple(items)
        group=_group(rows,ids,cap-shorter)
        if price+group.law.value>value:
            worst,value=len(groups),price+group.law.value
        groups.append(group)
        shorter+=len(ids)
        if shorter>cap:
            break
        price+=sum(rows[i].hit for i in ids)
    return Search(rows,k,tuple(groups),worst,value)


def _draw(options,rng):
    den=lcm(*(p.denominator for _,p in options))
    target=rng.randrange(den)
    for item,p in options:
        target-=int(p*den)
        if target<0:
            return item
    raise ValueError("incomplete distribution")


def order(group,rng):
    word=_draw(group.law.orders,rng)
    by_type=[list(labels) for labels in group.types]
    for labels in by_type:
        rng.shuffle(labels)
    return tuple(by_type[i].pop() for i in word)


def scan(row,rng):
    hidden=list(range(1,row.m))
    if not row.full:
        return tuple(hidden)
    first=_draw([(j,row.prices[j]/row.full) for j in hidden],rng)
    hidden.remove(first)
    rng.shuffle(hidden)
    return (first,*hidden)


@dataclass(frozen=True)
class Trip:
    route: int
    distance: F
    cost: F
    queries: tuple
    steps: tuple  # (route, link, direction) with directions 1, -1


def _world(rows,k,failed):
    items=tuple(failed)
    require(all(type(e) is tuple and len(e)==2 and all(type(x) is int for x in e)
                and 0<=e[0]<len(rows) and 0<=e[1]<rows[e[0]].m for e in items),
            "invalid physical link")
    bad=frozenset(items)
    require(len(bad)<=k and len({i for i,j in bad})<len(rows),
            "invalid closure count or no survivor")
    return bad


def replay(policy,failed,rng=None):
    """Execute a plan in one fixed world. For a randomized law supply a Random.

    Only endpoint disclosure and a paid scan expose statuses to the strategy.
    A record move may be physically truncated by a known or new closure.
    """
    require(type(policy) in (Plan,Search),"invalid strategy")
    rows,k=policy.rows,policy.k
    bad=_world(rows,k,failed)
    pos,depth=-1,0
    known={(i,0):(i,0) not in bad for i in range(len(rows))}
    queries=[]
    steps=[]

    def walk(i,h):
        nonlocal pos,depth
        if pos!=i:
            while depth:
                depth-=1
                require(rows[pos].reversible[depth] and known[pos,depth],
                        "impermissible retreat")
                steps.append((pos,depth,-1))
            pos=i
        require(depth<=h<=rows[i].m,"invalid move")
        while depth<h and known[i,depth]:
            steps.append((i,depth,1))
            depth+=1
            if depth<rows[i].m:
                known[i,depth]=(i,depth) not in bad

    def resolve(i,indices):
        if not known[i,0]:
            return False
        for j in indices:
            link=(i,j)
            if link not in known:
                queries.append(link)
                known[link]=link not in bad
            if not known[link]:
                return False
        return True

    def finish(i):
        walk(i,rows[i].m)
        require(depth==rows[i].m,"selected a closed route")
        distance=sum((rows[a].lengths[j] for a,j,_ in steps),F(0))
        cost=sum((rows[a].prices[j] for a,j in queries),F(0))
        return Trip(i,distance,cost,tuple(queries),tuple(steps))

    if type(policy) is Plan:
        a=policy.root
        while a.kind!="take":
            i=a.route
            if a.kind=="move":
                walk(i,a.depth)
                a=a.yes
            else:
                require(a.kind=="check","invalid deterministic action")
                a=a.yes if resolve(i,range(1,rows[i].m)) else a.no
        return finish(a.route)

    require(rng is not None,"a private random source is required")
    left=min(k,len(rows)-1)
    for group in policy.groups:
        for i in order(group,rng):
            if left==0 or (known[i,0] and resolve(i,scan(rows[i],rng))):
                return finish(i)
            left-=1
    raise ValueError("no survivor in reachable groups")
