"""Exhaustive branch and integer shift certificates for ctp.oriented.

Intervals bound dynamic continuation probabilities separately. A singleton
interval gives the actual expectation. Floors, endpoint prices and branch
preimage sizes are computed independently of the traveller.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
import json
from math import inf
from multiprocessing import get_context
from pathlib import Path
from typing import NamedTuple

from ctp.oriented import OrientedTraveller
from ctp.schedule import shift
from ctp.sim import World, audit
from .chain import check_return
from .exhaustive import distances, graph_words
from .ordered import restart_cost

P, Q, R = F(3,4), F(1,4), F(4,3)
C, Z, ALPHA = F(699051,1048576), F(35,36), F(5,12)
LOW, U, GAMMA = F(436907,524288), 1-C, C/P
X, TAU = (Z-C)/P, F(57143,100000)
BITS, RULE = 29, 1<<22
BETA = F(223023,1<<18), F(183501,1<<18)
ETA = F(37361,1<<18), F(56259,1<<18)

COEFFICIENTS = (1,P,Q,LOW,GAMMA,Z,C,P*Z,ALPHA-U,2*ALPHA-U,3*ALPHA-U)


def bounds(count, k):
    if k is None:
        return F(1643595,10**6)*count + F(11361,10**4)
    return F(1653207,10**6)*k + 1


def endpoints(g,s,closed):
    table, never = distances(g.n,g.edges,closed)
    return {e:tuple(sorted(table[s][v] if table[s][v]!=never else inf
                           for v in g.edges[e][:2])) for e in closed}


def terminal(cap,opt,xy,known,public):
    """Upper price for a covering phase with the indicated observations."""
    b = BETA[public]
    value = cap
    for e,(x,_) in xy.items():
        if e in known:
            continue
        if x <= X*opt:
            fee = b*Z*cap - (3*b/2-1)*x
        else:
            fee = max(C*cap, x if x<=P*cap else 0)
        value += 2*fee
    return value


def sequence(cap,opt,xy,public):
    """Bound including the preceding phase. Use raw, unrounded distances."""
    b = BETA[public]
    f = 1-TAU
    v = P*cap
    floor = C*cap
    cutoff = Z*v

    def price(w):
        return max(floor,(v+w)/2) if w<=cutoff else v

    value = cap
    for x,y in xy.values():
        if x<=X*opt:
            if public:
                disabled = b*Z*cap
                enabled = max(disabled,(1+Z)*v/2)
            else:
                enabled = disabled = b*Z*cap - (3*b/2-1)*x
        elif v<x:
            enabled = disabled = floor
        elif v<y:
            enabled,disabled = price(x),v
        else:
            base = max(floor,F(x+y,2)) if x<=cutoff else y
            enabled = f*base+TAU*price(y)
            disabled = f*max(floor,y)+TAU*v
        value += 2*(b*enabled+(1-b)*disabled)
    return value


def floors(cap):
    return tuple(cap*a//1 for a in COEFFICIENTS)


@lru_cache(maxsize=131072)
def factor(index,bits):
    return shift(index,bits,R)


def word(d,opt,index,bits=BITS):
    cap=d*factor(index,bits)
    out=[]
    while True:
        out.append(floors(cap))
        if cap>=opt:
            return tuple(out)
        cap*=R


@lru_cache(maxsize=1024,typed=True)
def profiles(d,opt,bits=BITS):
    if not (type(d) is int and type(opt) is int and 0<d<=opt
            and type(bits) is int and 4<=bits<=BITS):
        raise ValueError("invalid shift range")
    groups=[]
    start=0
    while start<1<<bits:
        key=word(d,opt,start,bits)
        lo,hi=start,1<<bits
        while hi-lo>1:
            mid=(lo+hi)//2
            if key==word(d,opt,mid,bits):
                lo=mid
            else:
                hi=mid
        groups.append((start,lo))
        start=hi
    return tuple(groups)


@lru_cache(maxsize=65536)
def caps(d,opt,start,end,bits):
    a,b=d*factor(start,bits),d*factor(end,bits)
    levels=[(a,b)]
    while a<opt:
        assert b<opt
        a*=R
        b*=R
        levels.append((a,b))
    assert P*b<opt<=a
    return tuple(levels)


class Refine(Exception):
    """The interval, as a whole, was insufficient to certify this bound."""


class Coin(NamedTuple):
    tag: str
    ends: tuple  # Right-exclusive bin endpoints at the tested cap.
    upper: int   # Largest possible size of bin zero (only force may vary).


class Request(Exception):
    pass


class Tape:
    """Read a prefix of branch indices, stopping at the next unknown draw."""
    def __init__(self, choices, world, left, right, public, last=False):
        self.choices=choices
        self.index=0
        self.world=world
        self.left=left
        self.right=right
        self.public=public
        self.last=last

    def getrandbits(self,width):
        note=self.world.notes[-1]
        if width==18:
            assert note==("phase",self.right) and self.index==0
            ends=(183501 if self.public else 223023,1<<18)
            coin=Coin("enable",ends,ends[0])
        elif width==20:
            tag,site=note
            assert tag=="order-draw" and site in {"split","chain"}
            ends=(599186,1<<20) if site=="split" else (466034,699051,1<<20)
            coin=Coin(site,ends,ends[0])
        elif width==1:
            assert note[:2]==("blocked","reverse")
            coin=Coin("validate",(1,2),1)
        else:
            assert width==22
            tag,r,count=note
            assert tag=="gap" and 0<=r<=1-LOW
            if not r:
                assert count==RULE
                return RULE-1 if self.last else 0
            w=(1-r)*self.right
            assert w.denominator==1 and w<=self.left
            low=(2*RULE*w)//self.right-RULE
            high=(2*RULE*w)//self.left-RULE
            assert 0<count==low<=high<=RULE and low<RULE
            coin=Coin("continue",(low,RULE),high)
        if len(self.choices)==self.index:
            raise Request(coin)
        index=self.choices[self.index]
        self.index+=1
        assert 0<=index<len(coin.ends)
        if self.last:
            return coin.ends[index]-1
        return coin.ends[index-1] if index else 0


class Measured(OrientedTraveller):
    """Check forward distances using the left cap on every right-cap leaf."""

    def _advance(self,path,stage,support=None):
        depth=len(self.steps)
        try:
            return super()._advance(path,stage,support)
        finally:
            delta=self._length(depth)
            if stage in {"prefix","primary"}:
                assert self._length()<=self.left
            elif stage in {"local","search"}:
                assert delta<=Q*self.left
            elif stage=="port":
                assert delta<(1-GAMMA)*self.left
            elif stage=="reverse":
                assert delta<=Z*self.left
                self.reverse=delta
            elif stage=="validation":
                assert self.reverse>C*self.cap and self.reverse+delta<=Z*self.left
            else:
                assert (stage in {"direct","prefix-2","attachment","force-1","force-2"}
                        or stage.startswith("chain-"))
                assert delta<=2*Q*self.left


def mix(coin,costs):
    """Extrema of an affine average over the continuation interval."""
    ends=coin.ends
    assert len(ends)==len(costs)
    assert all(i<j for i,j in zip((0,)+ends[:-1],ends))
    size=ends[-1]
    if len(costs)==2:
        a,b=costs
        if a==b:
            return a
        low,high=F(ends[0],size),F(coin.upper,size)
        return (b[0]+(low if a[0]>=b[0] else high)*(a[0]-b[0]),
                b[1]+(high if a[1]>=b[1] else low)*(a[1]-b[1]))
    assert coin.tag=="chain" and len(ends)==3 and ends[0]==coin.upper
    weights=[F(j-i,size) for i,j in zip((0,)+ends[:-1],ends)]
    return tuple(sum(w*c[b] for w,c in zip(weights,costs)) for b in (0,1))


def _events(notes,stats):
    for note in notes:
        tag=note[0]
        if tag=="chain":
            stats["chain_"+str(note[1])]+=1
            stats["order_"+note[3]]+=1
        elif tag=="blocked":
            stats["blocked_"+note[1]]+=1
        elif tag=="search":
            assert note[1]<=2
            stats["search_"+str(note[1])]+=1
        elif tag=="validation":
            stats["validate" if note[1] else "retrace"]+=1
        elif tag in {"only","gate","retry","primary-bridge","attachment","port",
                     "shortcut","split","gap","no-mark"}:
            stats[tag]+=1


@lru_cache(maxsize=131072)
def _common_floor(a,b):
    return floors(a)==floors(b)


def phase(g,s,t,closed,opt,known,left,right,stats,public,future=None,replay=False):
    """Extremal phase costs. A future returns bounds indexed by observations."""
    if not __debug__:
        raise RuntimeError("assertions required")
    assert 0<left<=right and (left>=opt)==(right>=opt)
    assert known<=closed and (left==right or _common_floor(left,right))
    stats["phases"]+=1
    stats["with_history"]+=int(bool(known))

    def simulate(choices,last):
        world=World(g,s,t,closed)
        tape=Tape(choices,world,left,right,public,last)
        nav=Measured(g,s,t,world.attempt,notes=world.notes,bitsource=tape,budgeted=public)
        nav.left=left
        nav.known.update(known)
        ok=nav.phase(right)
        assert tape.index==len(choices) and ok==(world.position==t)
        assert nav.pos==world.position and (ok or not nav.steps)
        return world,nav.known,ok

    def walk(choices):
        try:
            w,seen,ok=simulate(choices,False)
        except Request as exc:
            coin,=exc.args
        else:
            if replay:
                end,discovered,result=simulate(choices,True)
                assert seen==discovered and ok==result
                assert w.log==end.log and w.notes==end.notes
                stats["endpoint_replays"]+=1
            new=[e for e,opened in w.log if not opened]
            assert set(new).isdisjoint(known) and len(new)==len(set(new))
            assert seen==known.union(new) and seen<=closed
            assert w.length<=(2*len(new)+int(ok))*left
            stats["walks"]+=1
            _events(w.notes,stats)
            if ok:
                assert audit(g,s,t,closed,w.log)==w.length>=opt
                stats["early_successes"]+=int(left<opt)
            else:
                assert w.position==s and right<opt
                assert check_return(g,s,t,closed,w.log)==w.length
                assert distances(g.n,g.edges,seen)[0][s][t]>right
                stats["exhaustions"]+=1
                if future is not None:
                    a,b=future(frozenset(seen))
                    return w.length+a,w.length+b
            return w.length,w.length
        stats["branch_nodes"]+=1
        stats["varying_nodes"]+=int(coin.upper!=coin.ends[0])
        return mix(coin,[walk(choices+(i,)) for i in range(len(coin.ends))])

    return walk(())


def verify(g,s,t,closed,d,opt,k,*,bits=BITS,replay=False):
    """Enclose the expectation, checking each phase and the complete journey."""
    if not __debug__:
        raise RuntimeError("assertions required")
    closed=frozenset(closed)
    public=k is not None
    if public:
        if type(k) is not int or k<len(closed):
            raise ValueError("inadequate public count")
        k=min(k,len(g.edges))
    stats=Counter()
    xy=endpoints(g,s,closed)
    restart=restart_cost(g,s,t,closed,k,stats)
    if k==0:
        assert restart==opt
        stats["zero_count"]+=1
        stats["exact"]+=1
        return restart,restart,stats
    if public:
        # At most k-1 distinct slots can have paid a restart failure.
        values=[min(opt,x) for x,y in xy.values()]
        assert restart<=2*opt+2*(sum(values)-(min(values) if len(values)==k else 0))
    else:
        assert restart<=opt+2*sum(min(opt,x) for x,y in xy.values())

    @lru_cache(None)
    def optimistic(known):
        return distances(g.n,g.edges,known)[0][s][t]

    def group(start,end):
        levels=caps(d,opt,start,end,bits)
        sub=Counter()

        @lru_cache(None)
        def search(i,known):
            distance=optimistic(known)
            while distance>levels[i][1]:
                sub["skipped"]+=1
                i+=1
            left,right=levels[i]
            assert P*right<distance<=left
            result=phase(g,s,t,closed,opt,known,left,right,sub,public,
                         lambda nxt: search(i+1,nxt),replay)
            if opt<=left:
                allowance=terminal(left,opt,xy,known,public)
                if result[1]>allowance:
                    raise Refine("terminal",result,allowance,known)
            return result

        try:
            lo,hi=search(0,frozenset())
            budget=sequence(levels[-1][0],opt,xy,public)
            if hi>budget:
                raise Refine("sequence",(lo,hi),budget)
        except Refine as exc:
            if start==end:
                raise AssertionError((start,levels,exc.args)) from exc
            stats["refinements"]+=1
            stats["discarded_walks"]+=sub["walks"]
            mid=(start+end)//2
            return group(start,mid)+group(mid+1,end)
        finally:
            search.cache_clear()
        size=end-start+1
        sub["classes"]+=1
        sub["grid_indices"]+=size
        assert opt<=lo<=hi and (start<end or lo==hi)
        return [(size*lo,size*hi,start,end,sub)]

    try:
        assert optimistic(frozenset())==d
        assert optimistic(closed)==opt<1+sum(w for _,_,w in g.edges)
        rows=[]
        for a,b in profiles(d,opt,bits):
            rows.extend(group(a,b))
        stats["initial_classes"]=len(profiles(d,opt,bits))
        eta=ETA[public]
        target=bounds(len(closed),k)*opt
        while True:
            lo,hi=(eta*restart+(1-eta)*F(sum(row[i] for row in rows),1<<bits)
                   for i in (0,1))
            if bits!=BITS or hi<=target:
                break
            i=max(range(len(rows)),key=lambda j:rows[j][1]-rows[j][0])
            a,b,start,end,old=rows.pop(i)
            assert a<b and start<end,(lo,hi,target)
            mid=(start+end)//2
            stats["refinements"]+=1
            stats["discarded_walks"]+=old["walks"]
            rows.extend(group(start,mid))
            rows.extend(group(mid+1,end))
        for *_,row in rows:
            stats.update(row)
        assert stats["grid_indices"]==1<<bits and opt<=lo<=hi
        assert stats["classes"]==stats["initial_classes"]+stats["refinements"]
        stats["exact" if lo==hi else "enclosed"]+=1
        return lo,hi,stats
    finally:
        optimistic.cache_clear()


# Independent counts from enumerating the surviving connected components.
# None runs the main strategy. Integer entries are surplus public slots.
SMALL = (
    (2,(1,2,8),6,52),
    (3,(1,2,8),1098,14274),
    (4,(1,8),113304,2306688),
)
BROAD = (
    (4,(1,2,8),915660,None),
    (5,(1,),699060,None),
)


def work(args):
    n,weights,prefix,modes=args
    rows=[Counter() for _ in modes]
    assignments=pairs=unreachable=0
    for g,closed in graph_words(n,weights,prefix):
        assignments+=1
        dt,never=distances(n,g.edges,closed)
        d0=distances(n,g.edges,())[0] if closed else dt
        for s,t in permutations(range(n),2):
            if dt[s][t]==never:
                unreachable+=1
                continue
            pairs+=1
            for mode,stats in zip(modes,rows):
                k=None if mode is None else len(closed)+mode
                try:
                    _,_,counts=verify(g,s,t,closed,d0[s][t],dt[s][t],k,replay=n<4)
                except Exception as exc:
                    raise AssertionError((g.edges,closed,s,t,k)) from exc
                stats.update(counts)
                stats["cases"]+=1
    return assignments,pairs,unreachable,rows


def run(pool,full):
    if not __debug__:
        raise RuntimeError("assertions required")
    sets=[]
    totals=Counter()
    for n,weights,expected,classes in (SMALL+BROAD if full else SMALL[:2]):
        modes=(None,0,1) if classes else (None,0)
        alphabet=(0,*weights,*(-w for w in weights))
        depth=min(3,n*(n-1)//2)
        tasks=[(n,weights,v,modes) for v in product(alphabet,repeat=depth)]
        batch=map(work,tasks) if pool is None else pool.map(work,tasks)
        results=[Counter() for _ in modes]
        part=Counter()
        for assignments,pairs,unreachable,rows in batch:
            part.update(assignments=assignments,pairs=pairs,unreachable=unreachable)
            for summary,row in zip(results,rows,strict=True):
                summary.update(row)
        assert part["assignments"]==len(alphabet)**(n*(n-1)//2)
        assert part["pairs"]==expected
        assert part["pairs"]+part["unreachable"]==part["assignments"]*n*(n-1)
        totals.update(part)
        by_mode={}
        for slack,row in zip(modes,results,strict=True):
            assert row["cases"]==expected==row["exact"]+row["enclosed"]
            assert row["grid_indices"]==(expected-row["zero_count"])*(1<<BITS)
            if classes:
                assert row["varying_nodes"]==row["enclosed"]==0
                if slack is None:
                    assert row["initial_classes"]==classes
            by_mode["unknown" if slack is None else "surplus_"+str(slack)]=row
            totals.update(row)
        sets.append(dict(n=n,weights=weights,settings=by_mode,counts=part))
        print(n,weights,dict(part),[(m,r["walks"],r["enclosed"])
                                    for m,r in by_mode.items()],flush=True)
    if full:
        assert totals["varying_nodes"]>0 and totals["last_slot_plans"]>0
    return dict(counts=totals,sets=sets,grid_bits=BITS,policy="oriented",full=full)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs",type=int,default=1)
    cli.add_argument("--full",action="store_true")
    cli.add_argument("--output",type=Path)
    args=cli.parse_args()
    if args.jobs==1:
        report=run(None,args.full)
    else:
        with ProcessPoolExecutor(args.jobs,mp_context=get_context("spawn")) as pool:
            report=run(pool,args.full)
    print("ALL",dict(report["counts"]),flush=True)
    if args.output:
        args.output.write_text(json.dumps(report,sort_keys=True,indent=2)+"\n")
