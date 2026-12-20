"""Exact finite verification for the two nested trials and initial mixture.

Group only identical floor decisions. Expand both children of every adaptive
coin. Keep distinct discovered-failure sets until a successful branch absorbs
their mass. No simulation seeds or floating point enter this checker.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache

from ctp.chain import ChainTraveller, RATIO, grid_bits
from ctp.guard import restart
from ctp.schedule import shift
from ctp.sim import World, audit
from .exhaustive import distances
from .expected import _distances


C = F(693,1000)
P = F(753,1000)
M = F(177,256)
ETA = F(14371,65536)


def representative(cap):
    """Smallest rational inducing exactly the seven integer thresholds."""
    return max(F(1000*(a*cap//1000),a) for a in (247,753,892,248,355,448,1000))


@lru_cache(maxsize=262144)
def factor(j,bits):
    return shift(j,bits,RATIO)


@lru_cache(maxsize=2048, typed=True)
def profiles(bits,d,opt):
    _distances(d,opt)
    if type(bits) is not int or bits<4:
        raise ValueError("invalid grid parameters")
    def word(index):
        cap=d*factor(index,bits)
        out=[]
        while True:
            out.append(representative(cap))
            if cap>=opt:
                return tuple(out)
            cap*=RATIO

    groups=[]
    i, size = 0, 1<<bits
    while i<size:
        w=word(i)
        lo,hi=i,size
        while hi-lo>1:
            mid=(lo+hi)//2
            if w==word(mid):
                lo=mid
            else:
                hi=mid
        groups.append((w,hi-i))
        i=hi
    return tuple(groups)


class Branches:
    """Use one representative for each of the two preimages of inner_first."""
    def __init__(self,todo):
        self.todo=todo
        self.fixed=todo.pop()
        self.used=[]
        self.probability=F(1)

    def getrandbits(self,width):
        assert width==8
        if len(self.fixed)>len(self.used):
            value=self.fixed[len(self.used)]
        else:
            self.todo.append(tuple(self.used)+(177,))
            value=0
        self.used.append(value)
        self.probability *= M if value==0 else 1-M
        return value


def prices(g,s,t,closed,opt):
    dt,unreachable=distances(g.n,g.edges,closed)
    assert dt[s][t]==opt and opt<unreachable
    result={}
    for e in closed:
        u,v,_=g.edges[e]
        x=min(dt[s][u],dt[s][v])
        result[e]=None if x==unreachable else x
    return result


def check_return(g,s,t,blocked,log):
    u,total=s,0
    for e,ok in log:
        a,b,w=g.edges[e]
        assert u in (a,b) and u!=t and ok==(e not in blocked)
        if ok:
            total+=w
            u=a if u==b else b
    assert u==s
    return total


def phase_distribution(g,s,t,blocked,cap,opt,k,known=frozenset(),delta=None,stats=None):
    todo,leaves=[()],[]
    assert known.issubset(blocked)
    while todo:
        tape=Branches(todo)
        w=World(g,s,t,blocked)
        tr=ChainTraveller(g,s,t,w.attempt,k=k,bitsource=tape,notes=w.notes)
        tr.known.update(known)
        ok=tr.phase(cap)
        assert len(tape.used)>=len(tape.fixed) and ok==(w.position==t)
        new=[e for e,opened in w.log if not opened]
        assert set(new).isdisjoint(known) and len(new)==len(set(new))
        assert tr.known==known.union(new) and tr.known<=blocked
        if ok:
            assert audit(g,s,t,blocked,w.log)==w.length>=opt
        else:
            assert w.position==s and cap<opt
            assert check_return(g,s,t,blocked,w.log)==w.length
            assert distances(g.n,g.edges,tr.known)[0][s][t]>cap
        assert w.length <= (2*len(new)+int(ok))*cap
        if stats is not None:
            stats["walks"]+=1
            stats["early_successes"]+=int(ok and cap<opt)
            stats["exhaustions"]+=int(not ok)
            for entry in w.notes:
                why=entry[0]
                if why in {"blocked","chain","dead"}:
                    stats[why+"_"+str(entry[1])]+=1
                elif why in {"only","split","gate","retry","primary-bridge"}:
                    stats[why]+=1
        leaves.append((tape.probability,ok,w.length,frozenset(tr.known)))
    assert sum(p for p,*_ in leaves)==1
    if cap>=opt:
        if delta is None:
            delta=prices(g,s,t,blocked,opt)
        allowance=sum(max(C*cap,x if x is not None and x<=P*cap else 0)
                      for e,x in delta.items() if e not in known)
        assert sum(p*c for p,ok,c,_ in leaves)<=cap+2*allowance
    return tuple(leaves)


def expected(g,s,t,closed,d,opt,k):
    stats=Counter()
    closed=frozenset(closed)
    if k is not None:
        k=min(k,len(g.edges))
        if k<len(closed):
            raise ValueError("insufficient budget")
    if s==t:
        return F(0),stats
    _distances(d,opt)
    delta=prices(g,s,t,closed,opt)
    w=World(g,s,t,closed)
    restart(g,s,t,w.attempt,k=k)
    assert audit(g,s,t,closed,w.log)==w.length
    assert w.length == opt + 2*sum(delta[e] for e,ok in w.log if not ok)
    stats["restart_walks"]+=1
    if k==0:
        assert w.length==opt
        stats["zero_k"]+=1
        return F(opt),stats

    bits=grid_bits(g,k)
    size=1<<bits
    stats["grid_indices"]+=size
    lookup={}
    total=F(0)
    offset=0
    for word,count in profiles(bits,d,opt):
        stats["profiles"]+=1
        # Every shift in this class gives exactly the same distribution.
        # The mixed-cap price is nondecreasing, so check the smallest cap.
        star=d*factor(offset,bits)*RATIO**(len(word)-1)
        assert P*star<opt<=star
        offset+=count
        live={frozenset():F(1)}
        subtotal=F(0)
        for cap in word:
            remaining=defaultdict(F)
            for known,mass in live.items():
                if (known,cap) not in lookup:
                    lookup[known,cap]=phase_distribution(
                        g,s,t,closed,cap,opt,k,known,delta,stats)
                    stats['phases']+=1
                    stats["with_history"]+=int(bool(known))
                for p,ok,cost,revealed in lookup[known,cap]:
                    subtotal+=mass*p*cost
                    if not ok:
                        remaining[revealed]+=mass*p
            live=remaining
            if not live:
                break
        assert not live
        budget=star+2*sum(P*star if x is not None and x<=P*star else C*star
                          for x in delta.values())
        assert subtotal<=budget,(word,subtotal,budget)
        total+=subtotal*count
    assert offset==size
    value=ETA*w.length+(1-ETA)*total/size
    assert opt<=value<=(F(1123,1000)+F(1689732,10**6)*len(closed))*opt
    return value,stats
