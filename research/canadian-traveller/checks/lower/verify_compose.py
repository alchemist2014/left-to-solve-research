"""Independent exact checks of the recursive hidden-slot lower bound.
Python 3.11+, standard library. All calculations are exact rational ones.
A nonempty tuple denotes a downward path in a rooted tree or its last edge.
"""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as R
from functools import cache
from itertools import permutations
import json


@dataclass
class Game:
    rank: int
    q: int
    arms: dict
    live: dict
    dead: dict


def star(h):
    leaves = frozenset((i,) for i in range(h))
    live = {leaves - {w}: R(1,h) for w in leaves}
    return Game(h,h,dict.fromkeys(leaves,R(1)),live,{leaves:R(1)})


def simple(n, r, lam):
    trunks = {(i,) for i in range(n)}
    prices = {(i,b): (r if b else R(1)) for i in range(n) for b in (0,1)}
    prior = {}
    for i in range(n):
        for b, w in [(0,R(1)),(1,lam)]:
            f = trunks-{(i,)} | {(i,1-b)}
            prior[frozenset(f),(i,b)] = w
    for i,j in permutations(range(n),2):
        f = trunks-{(i,),(j,)} | {(i,0),(i,1)}
        prior[frozenset(f),(j,)] = R(1)
    mass = sum(prior.values())
    return prices, {k:v/mass for k,v in prior.items()}


def nest(n, r, lam, inner):
    prices, prior = simple(n,r,lam)
    arms = {}
    for x,d in prices.items():
        arms.update({x+s:d*p for s,p in inner.arms.items()})
        arms[x+(-1,0)] = arms[x+(-1,1)] = d
    live,dead = defaultdict(R), defaultdict(R)
    for (f,winner),weight in prior.items():
        if len(winner)==2:
            root = winner
            extra = {root+(-1,0),root+(-1,1)}
        else:
            root = winner+(0,)
            extra = {root+(-1,),winner+(1,)}
        for g,mass in inner.live.items():
            blocked = f | extra | {root+s for s in g}
            live[blocked] += weight*mass*inner.q/(inner.q+2)
        for g,mass in inner.dead.items():
            blocked = f | extra | {root+s for s in g}
            dead[blocked] += weight*mass
            for a in extra:
                live[blocked-{a}] += weight*mass/(inner.q+2)
    return Game(inner.rank+n+2,inner.q+2,arms,dict(live),dict(dead))


def verify(game):
    """Check all live and dead worlds, then independently optimize two metrics.

    At each set F of known failures optimize expected cost on live worlds.
    Also maximize q * live probability of success minus dead expected distinct
    failures under arbitrary voluntary stopping rules. Masses at F are kept
    unnormalized, so posterior continuation objectives simply add.
    """
    h,q,arms = game.rank, game.q, game.arms
    prefixes = {l:{l[:j] for j in range(1,len(l)+1)} for l in arms}
    cheap = {}
    for l,chain in prefixes.items():
        for f in chain:
            cheap[f] = min(cheap.get(f,arms[l]),arms[l])
        assert (chain-{l}).isdisjoint(arms)
    assert min(arms.values())>=1
    mean = 0
    for dead,law in [(True,game.dead),(False,game.live)]:
        assert sum(law.values()) == 1
        for f,w in law.items():
            assert w>0 and len(f)==h-int(not dead) and f<=cheap.keys()
            ok = []
            for l,chain in prefixes.items():
                assert len(f & chain)<=1
                if not f & chain:
                    ok.append(arms[l])
            assert bool(ok)!=dead
            if not dead:
                mean += w*min(ok)

    @cache
    def visit(seen):
        live = {f:w for f,w in game.live.items() if seen<=f}
        dead = {f:w for f,w in game.dead.items() if seen<=f}
        p,d = sum(live.values()),sum(dead.values())
        if not p:
            return p,d,0,0
        available = set.union(*(set(f) for f in list(live)+list(dead))) - seen
        best, maximum = None, 0
        for leaf,price in arms.items():
            if seen & prefixes[leaf]:
                continue
            cost = price*p
            payoff = q*p
            failed_p,failed_d = 0,0
            for f in prefixes[leaf] & available:
                weight,dead_weight,later,advantage = visit(seen|{f})
                cost += cheap[f]*weight+later
                payoff += advantage-q*weight-dead_weight
                failed_p += weight
                failed_d += dead_weight
            assert failed_d==d and failed_p<=p
            best = cost if best is None else min(cost,best)
            maximum = max(maximum,payoff)
        assert best is not None
        return p,d,best,maximum

    _,_,optimum,slack = visit(frozenset())
    assert slack == 0
    return optimum,mean,visit.cache_info().currsize


def test_tree(seed,ns):
    r,lam = R(31,30),R(64,59)
    inner = star(seed)
    lower,mean,states = verify(inner)
    assert lower==seed and mean==1
    for n in ns:
        prices,prior = simple(n,r,lam)
        x,y = r-1,lam-1
        den = n*(n+lam*r)
        g = n*(y-x-n*x*y)+sum(min(0,(j*j+1+(j-1)*y)*x-2*y)
                                for j in range(1,n+1))
        po = sum(w*min(d for l,d in prices.items() if l[:len(slot)]==slot)
                 for (_,slot),w in prior.items())
        assert po==den/(n*(n+lam))
        q = inner.q
        lower = po*(n+1+g/den)-r + po*(q*lower+4*q+4)/(q+2)
        upper = po*(q*mean+2*r)/(q+2)
        inner = nest(n,r,lam,inner)
        exact,mean,states = verify(inner)
        assert exact>=lower and mean<=upper
    return dict(seed=seed,levels=ns,rank=inner.rank,q=inner.q,
                live=len(inner.live),dead=len(inner.dead),arms=len(inner.arms),
                states=states,lower=str(lower),exact=str(exact),
                informed=str(mean),max_stopping_advantage=0)


def arithmetic():
    B,M = 10000,1000
    g = R(1,250)
    worst = (R(1,4000)+(1+R(3,M))/(B-1)
             +R(200,99)*(R(2,B-1)+(1+R(1,B-1))/4000))
    assert worst < g/2
    assert ((R(13,3000)-R(1,4*M*M)) /
            (R(51,50)+R(201,200*M)+R(1,4*M*M))) >= g
    count = 0
    for K in [M, M*B-1, M*B, M*B+1, M*B**2, 10**18+123, 10**60,10**100]:
        sizes=[]
        t=K//B
        while t>=M:
            sizes.append(t)
            t//=B
        q=h=K-sum(n+2 for n in sizes)
        assert h>=R(99,100)*K
        p=R(1)
        L=R(h)
        for j,n in enumerate(sizes):
            a=R(j,500)
            delta=R(1,4*n)
            r,lam = 1+delta, 1+R(n,50)
            po=(n+lam*r)/(lam+n)
            assert p-1<=R(1,n*(B-1))
            left=delta+(n+3)*(p-1)+R(2,q)*(h-q+a+1+delta*(h+a+n+3))
            assert left <= worst
            L=po*(n+g-delta+(q*L+4*q+4)/(q+2))
            p=po*(q*p+2*r)/(q+2)
            h+=n+2
            q+=2
            assert L>=(h+a+g/2)*p
            count+=1
        assert h==K
    return dict(steps=count,upper_error=str(worst),step_gain=str(g/2))


def main():
    trees=[test_tree(h,[n]) for h in (1,2,3) for n in (1,2,3)]
    trees.extend(test_tree(1,ns) for ns in ([1,1],[2,1],[1,2]))
    print(json.dumps({"geometric":arithmetic(),"trees":trees},indent=2))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    main()

