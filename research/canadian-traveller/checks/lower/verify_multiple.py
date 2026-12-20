"""Exact checks of the multi-distinguished-group outer game.

The unrestricted oracle allows arbitrary interleaving. All values are
weighted sums over possible winners averaged under the pattern law.
Conditional statuses of unexamined groups sample without replacement.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations,product
from math import comb,isqrt
import json


def tiers(B,m,b):
    rho = (B-1)/B
    Y = rho/(8-rho)
    points = [Q(j,2*m) for j in range(m,-1,-1)]
    def f(z):
        return (1+Y)*z
    def F(z):
        return z*f(z)/2
    y = [rho*(F(x)-F(z)) for x,z in zip(points,points[1:])]
    c = [Q(0)]
    for x,a in zip(points,y):
        c.append(c[-1]+2*a/f(x))
    assert sum(y)==Y and c[-1]<=rho
    U = sum(a*((b-1-m+i)*c[i]+sum(c[i+1:]))/(b-1)
            for i,a in enumerate(y,1))
    integral = sum(c[i]*(F(x)-F(z))-2*sum(y[:i])*(x-z)
                   for i,(x,z) in enumerate(zip(points,points[1:]),1))
    assert integral == sum(y[i]*(c[i+1]/rho-2*points[i]) for i in range(m))
    num = Y-U/rho+integral
    assert 0<=rho*(1+Y)/24-num<=Y/m+Y*m/(b-1)
    return y,c


def solve(n,r,b,y,c):
    """Use a Bellman equation with optional interleaving of pending options."""
    M,m,Y = isqrt(n),len(y),sum(y)
    H = n+r*(b-1)
    W = H+r*b*(M-1)+n*Y
    premium = [n*m*a/(r*(b-1)) for a in y]
    price = [1+x/n for x in c]
    @cache
    def mass(q,j,pending):
        return q-j+j*b*M+j*n*Y/r+sum(pending)
    @cache
    def best(q,j,pending,force):
        total = mass(q,j,pending)
        if not total:
            return Q(0)
        options = []
        for ix,w in enumerate(pending):
            if ix and pending[ix-1]==w:
                continue
            rest=pending[:ix]+pending[ix+1:]
            options.append(2*total-w+best(q,j,rest,force))
        if q and not (pending and force):
            for ell,d in enumerate(price):
                after = 0
                if q>j:
                    remaining = mass(q-1,j,pending)
                    after += Q(q-j,q)*(remaining+best(q-1,j,pending,force))
                if j:
                    for i,w in enumerate(premium,1):
                        more = [M+w]*(b-1-int(ell>=i)) + [Q(M)]*int(ell>=i)
                        rest = tuple(sorted(pending+tuple(more)))
                        remaining = mass(q-1,j-1,rest)
                        after += Q(j,m*q)*(remaining+best(q-1,j-1,rest,force))
                options.append(total*d+after)
        return min(options)

    arbitrary = best(n,r,(),False)
    grouped = best(n,r,(),True)
    # Conditional expression for paying the full first-attempt surcharge
    # on fresh groups, with the exchange bound charged only when negative.
    expression = H*W+n*Y
    error = 0
    relaxed = expression
    for q in range(1,n+1):
        for j in range(max(0,r+q-n),min(r,q)+1):
            chance = Q(comb(q,j)*comb(n-q,r-j),comb(n,r))
            debit = [2*n*sum(y[:ell],Q(0))*j/(r*q) for ell in range(m+1)]
            expression += chance*min(w*mass(q,j,())/n-d for w,d in zip(c,debit))
            relaxed += chance*min(w*(q+j*n*Y/r)/n-d for w,d in zip(c,debit))
            per_slot = 2*(M-1)*(1-Q(j,q))-2*n*Y*j/(r*q)
            error -= chance*min(0,per_slot)*(r-j)*(b-1)
    assert arbitrary<=grouped==expression,(n,r,b,y,c,arbitrary,grouped,expression)
    assert relaxed<=expression and arbitrary>=expression-error
    count=best.cache_info().currsize
    best.cache_clear()
    mass.cache_clear()
    return arbitrary,grouped,error,count


def exhaustive(n,r,b,y,c):
    """Direct world enumeration with labeled groups for independent comparison."""
    m,M=len(y),isqrt(n)
    worlds={}
    for chosen in combinations(range(n),r):
        for shapes in product(range(1,m+1),repeat=r):
            p=[0]*n
            for g,i in zip(chosen,shapes):
                p[g]=i
            slots=[(g,t) for g,i in enumerate(p)
                          for t in range(b if i else 1)]
            for g,t in slots:
                w=(Q(1) if not p[g] else Q(M) if t==0 else
                   M+n*m*y[p[g]-1]/(r*(b-1)))
                worlds[tuple(p),g,t]=w/(comb(n,r)*m**r)
    @cache
    def visit(state,known):
        available=[]
        for g,(shape,k) in enumerate(known):
            if shape<0:
                choices=range(m+1)
            elif not shape:
                continue
            else:
                choices=[t for t in range(b) if t not in k]
            for ell in choices:
                branches={}
                value=0
                for item in state:
                    p,winner,slot=item
                    i=p[g]
                    trial=ell if shape>=0 else int(i!=0 and ell>=i)
                    mass=worlds[item]
                    value+=mass*(1+c[ell]/n if shape<0 else 1)
                    if winner==g and slot==trial:
                        continue
                    value+=mass
                    branches.setdefault((i,k|{trial}),[]).append(item)
                for obs,items in branches.items():
                    new=known[:g]+(obs,)+known[g+1:]
                    value+=visit(tuple(items),new)
                available.append(value)
        return min(available)
    val=visit(tuple(worlds),tuple((-1,frozenset()) for _ in range(n)))
    stats=visit.cache_info().currsize
    visit.cache_clear()
    return val,stats,len(worlds)


def main():
    fast=slow=cases=worlds=interleaving=0
    for m in (1,2):
        for b in (m+1,m+2):
            y,c=tiers(Q(2),m,b)
            for n,r in [(2,2),(3,2),(3,3),(6,2),(16,3),(30,2),(75,3)]:
                arbitrary,grouped,error,count = solve(n,r,b,y,c)
                fast+=count
                cases+=1
                interleaving+=int(arbitrary<grouped)
                if n<=3 and b<=3:
                    direct,states,size=exhaustive(n,r,b,y,c)
                    assert arbitrary==direct
                    slow+=states
                    worlds+=size
    for m in (1,2,5,20):
        for b in (m+1,10*m,10**6):
            tiers(Q(101,100),m,b)
    B=Q(101,100)
    rho=Q(1,101)
    Y=rho/(8-rho)
    m,b,sqrt_r=1000,10**6,10**4
    numerator=(rho*(1+Y)/24-Y/m-Y*m/(b-1)
               -2*(rho+2)*Y/sqrt_r)
    lower=numerator/((1+Y)*(B-1))
    assert lower>Q(1,25)
    print(json.dumps(dict(cases=cases,states=fast,direct_worlds=worlds,
                          direct_states=slow,beneficial_interleaving=interleaving,
                          fixed_bound=str(lower),limit="1/24"),indent=2))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    main()

