"""Finite certificates for the ordered-region policy, including dynamic coins.

For each interval of shifts the discrete branches are fixed, except that an
additional forced branch may appear as L increases. Explore the right-hand
endpoint and take independent upper bounds for each Bernoulli continuation.
Floyd-Warshall supplies all optimum distances and blocked-edge prices.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
import json
from multiprocessing import get_context
from pathlib import Path

from ctp.ordered import OrderedTraveller, restart_or_single
from ctp.schedule import shift
from ctp.sim import World, audit
from .chain import check_return, prices
from .exhaustive import distances, graph_words


P, Q, R = F(3,4), F(1,4), F(4,3)
C, ETA = F(699051,1048576), F(1168607,4194304)
U, ALPHA, LOW = 1-C, F(349526,699051), F(436907,524288)
BITS, RULE = 20, 1 << 22


def bounds(actual, k):
    if k == 0:
        return F(1)
    return (F(1671712,1000000)*actual+F(1115,1000) if k is None else
            F(1671712,1000000)*k+F(976,1000))


@lru_cache(None)
def coefficients(depth):
    return (1,P,Q,LOW) + tuple(v for i in range(1,depth+1)
                               for v in (i*ALPHA-U, Q+U-i*ALPHA))


def floors(cap, depth):
    return tuple((cap*a)//1 for a in coefficients(depth))


@lru_cache(maxsize=65536)
def factor(index,bits):
    return shift(index,bits,R)


def word(d,opt,depth,bits,index):
    cap=d*factor(index,bits)
    out=[]
    while True:
        out.append(floors(cap,depth))
        if cap>=opt:
            return tuple(out)
        cap*=R


@lru_cache(maxsize=2048,typed=True)
def profiles(d,opt,depth,bits=BITS):
    if not (type(d) is int and type(opt) is int and 0<d<=opt
            and type(depth) is int and 0<=depth
            and type(bits) is int and 4<=bits<=BITS):
        raise ValueError("invalid shift parameters")
    out=[]
    start=0
    while start<1<<bits:
        key=word(d,opt,depth,bits,start)
        lo,hi=start,1<<bits
        while hi-lo>1:
            mid=(lo+hi)//2
            if key==word(d,opt,depth,bits,mid):
                lo=mid
            else:
                hi=mid
        out.append((start,lo))
        start=hi
    return tuple(out)


def rate(price, cap):
    return (2*price*RULE)//cap-RULE


def interval(price, left, right):
    bottom,top=rate(price,right),rate(price,left)
    assert 0<bottom<=top<=RULE
    return F(bottom,RULE),F(top,RULE)


def upper(bottom,top,yes,no):
    return no+(top if yes>=no else bottom)*(yes-no)


class Split(Exception):
    """The interval overestimate was inconclusive. Refine until singleton."""


def tree_cost(tree, future=None):
    if len(tree)==2:
        cost,known=tree
        return cost if known is None or future is None else cost+future(known)
    lo,hi,yes,no=tree
    return upper(lo,hi,tree_cost(yes,future),tree_cost(no,future))


class Request(Exception):
    pass


class Tape:
    """Try the last draw in the left branch and first draw in the right."""
    def __init__(self,values,world,left,right):
        self.values=values
        self.index=0
        self.world=world
        self.left=left
        self.right=right

    def getrandbits(self,width):
        if width==20:
            lo=hi=C
            count=699051
        else:
            assert width==22
            tag,r,count=self.world.notes[-1]
            assert tag=="gap" and 0<=r<=1-LOW
            if r==0:
                assert count==RULE
                return RULE-1
            w=(1-r)*self.right
            assert w.denominator==1 and w<=self.left
            lo,hi=interval(int(w),self.left,self.right)
            assert count==lo*RULE and 0<count<RULE
        if self.index==len(self.values):
            raise Request(lo,hi,count)
        answer=self.values[self.index]
        self.index+=1
        assert answer in (count-1,count)
        return answer


class Measured(OrderedTraveller):
    """Check the forward steps of every attempt, including successful ones."""
    def _advance(self,path,stage,support=None):
        depth=len(self.steps)
        try:
            return super()._advance(path,stage,support)
        finally:
            if stage in {"primary","prefix","complete"}:
                assert self._length()<=self.left
            else:
                assert self._length(depth)<=2*Q*self.left


def phase(g,s,t,closed,opt,k,known,left,right,delta,stats):
    """All permitted decisions at a fixed cap or in a common floor class."""
    assert 0<left<=right and (left>=opt)==(right>=opt)
    assert known<=closed
    if left!=right:
        depth=max(0,len(closed)-len(known)-1)
        assert floors(left,depth)==floors(right,depth)
    stats["phases"]+=1
    stats["with_history"]+=int(bool(known))

    def walk(values):
        w=World(g,s,t,closed)
        tape=Tape(values,w,left,right)
        nav=Measured(g,s,t,w.attempt,k=k,bitsource=tape,notes=w.notes)
        nav.left=left
        nav.known.update(known)
        try:
            ok=nav.phase(right)
        except Request as split:
            lo,hi,count=split.args
        else:
            assert len(values)==tape.index and ok==(w.position==t)
            new=[e for e,opened in w.log if not opened]
            assert set(new).isdisjoint(known) and len(new)==len(set(new))
            assert nav.known==known.union(new) and nav.known<=set(closed)
            assert w.length <= (2*len(new)+int(ok))*left
            if ok:
                assert audit(g,s,t,closed,w.log)==w.length>=opt
                stats["early_successes"]+=int(left<opt)
            else:
                assert w.position==s and right<opt
                assert check_return(g,s,t,closed,w.log)==w.length
                assert distances(g.n,g.edges,nav.known)[0][s][t]>right
                stats["exhaustions"]+=1
            stats["walks"]+=1
            for note in w.notes:
                if note[0] in {"chain","blocked","no-mark"}:
                    stats[note[0]+"_"+str(note[1])]+=1
                elif note[0] in {"split","only","gate","retry","primary-bridge","gap"}:
                    stats[note[0]]+=1
            return w.length,None if ok else frozenset(nav.known)
        stats["branch_nodes"]+=1
        stats["varying_nodes"]+=int(lo<hi)
        return lo,hi,walk(values+(count-1,)),walk(values+(count,))

    tree=walk(())
    if left>=opt:
        price=sum(max(C*left,x if x is not None and x<=P*left else 0)
                  for e,x in delta.items() if e not in known)
        if tree_cost(tree)>left+2*price:
            if left==right:
                raise AssertionError((left,tree_cost(tree),price,known))
            raise Split()
    return tree

def restart_cost(g,s,t,closed,k,stats):
    """Expand every positive plan count after a last-slot switch."""
    def walk(draw):
        class Last:
            def getrandbits(self,bits):
                tag,_,width,_=w.notes[-1]
                assert tag=="last" and width==bits and 0<=draw<1<<bits
                return draw

        w=World(g,s,t,closed)
        tr=OrderedTraveller(g,s,t,w.attempt,k=k,bitsource=Last(),notes=w.notes)
        restart_or_single(tr)
        assert audit(g,s,t,closed,w.log)==w.length
        stats["restart_walks"]+=1
        return w

    first=walk(0)
    switches=[n for n in first.notes if n[0]=="last"]
    if not switches:
        assert k is None or k==0 or len([1 for _,ok in first.log if not ok])<k-1
        return F(first.length)
    assert len(switches)==1 and k is not None and k>0
    _,ids,bits,counts=switches[0]
    assert len(ids)==len(g.edges)-k+1
    assert all(isinstance(i,int) and i>=0 for i in counts) and sum(counts)==1<<bits
    offset=total=0
    for size in counts:
        if size:
            w=first if offset==0 else walk(offset)
            if size>1:
                assert w.log==walk(offset+size-1).log
            total+=w.length*size
            stats["last_slot_plans"]+=1
        offset+=size
    return F(total,offset)


@lru_cache(maxsize=32768)
def caps(d,opt,start,end):
    left,right=d*factor(start,BITS),d*factor(end,BITS)
    seq=[(left,right)]
    while left<opt:
        assert right<opt
        left*=R
        right*=R
        seq.append((left,right))
    assert P*right<opt<=left
    return tuple(seq)


def verify(g,s,t,closed,d,opt,k):
    """An upper bound on the full expectation plus finite coverage counts."""
    if not __debug__:
        raise RuntimeError("assertions required")
    stats=Counter()
    closed=frozenset(closed)
    if k is not None:
        k=min(k,len(g.edges))
        if k<len(closed):
            raise ValueError("inadequate public bound")
    delta=prices(g,s,t,closed,opt)
    restart=restart_cost(g,s,t,closed,k,stats)
    if k==0:
        assert restart==opt
        stats["zero_count"]+=1
        return F(opt),stats
    pad=0 if k is None else k-len(closed)
    z=sum(min(opt,max(P*opt,x if x is not None else opt)) for x in delta.values())
    saved=0 if k is None else F(opt,2)
    assert restart<=opt+2*(z+pad*opt)-saved
    depth=max(0,len(closed)-1)

    def group(start,end):
        seq=caps(d,opt,start,end)
        sub=Counter()
        @lru_cache(None)
        def search(i,known):
            left,right=seq[i]
            tree=phase(g,s,t,closed,opt,k,known,left,right,delta,sub)
            return tree_cost(tree,lambda nxt: search(i+1,nxt))
        try:
            value=search(0,frozenset())
            star=seq[-1][0]
            budget=star+2*sum(P*star if x is not None and x<=P*star else C*star
                              for x in delta.values())
            assert value<=budget,(start,end,value,budget)
        except Split:
            assert start<end
            mid=(start+end)//2
            stats["subdivisions"]+=1
            return group(start,mid)+group(mid+1,end)
        finally:
            search.cache_clear()
        stats.update(sub)
        stats["classes"]+=1
        stats["grid_indices"]+=end-start+1
        return (end-start+1)*value

    total=sum(group(i,j) for i,j in profiles(d,opt,depth))
    assert stats["grid_indices"]==1<<BITS
    bound=ETA*restart+(1-ETA)*total/(1<<BITS)
    # The independent interval maxima can be looser than any common shift.
    # If this upper bound fails the theorem, the reviewer must refine it.
    assert opt<=bound<=bounds(len(closed),k)*opt,(bound,opt,k)
    return bound,stats


def work(args):
    n,weights,word_prefix,modes=args
    stats=Counter()
    for g,closed in graph_words(n,weights,word_prefix):
        stats["assignments"]+=1
        dt,never=distances(n,g.edges,closed)
        d0=distances(n,g.edges,())[0] if closed else dt
        for s,t in permutations(range(n),2):
            if dt[s][t]==never:
                stats["unreachable"]+=1
                continue
            stats["pairs"]+=1
            for mode in modes:
                k=None if mode is None else len(closed)+mode
                try:
                    _,counts=verify(g,s,t,closed,d0[s][t],dt[s][t],k)
                except Exception as exc:
                    raise AssertionError((g.edges,closed,s,t,k)) from exc
                stats.update(counts)
                stats["cases"]+=1
    return stats


def run(pool,full):
    tasks=[(2,(1,2,8),(0,1,None)),(3,(1,2,8),(0,1,None))]
    if full:
        tasks += [(4,(1,8),(1,None)), (4,(1,2,8),(0,)), (5,(1,),(0,))]
    details=[]
    total=Counter()
    for n,weights,modes in tasks:
        alphabet=(0,*weights,*(-w for w in weights))
        depth=min(3,n*(n-1)//2)
        worklist=[(n,weights,v,modes) for v in product(alphabet,repeat=depth)]
        batch=map(work,worklist) if pool is None else pool.map(work,worklist)
        counts=sum(batch,Counter())
        assert counts["assignments"]==len(alphabet)**(n*(n-1)//2)
        assert counts["pairs"]+counts["unreachable"]==counts["assignments"]*n*(n-1)
        assert counts["cases"]==counts["pairs"]*len(modes)
        assert counts["grid_indices"]==(counts["cases"]-counts["zero_count"])*(1<<BITS)
        total.update(counts)
        details.append(dict(n=n,weights=weights,slack=modes,counts=counts))
        print(n,weights,modes,dict(counts),flush=True)
    return dict(counts=total,sets=details,grid_bits=BITS,policy="ordered")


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
