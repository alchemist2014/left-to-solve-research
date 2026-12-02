"""Exact independent checks in Z[z]/Phi_N(z). No external dependencies."""
from functools import lru_cache
from itertools import combinations
from math import comb,gcd
import json

def remainder(f,g):
    f=list(f)
    while len(f)>=len(g):
        a=f.pop()
        for j,b in enumerate(g[:-1]):
            f[len(f)-len(g)+1+j]-=a*b
    return tuple(f+[0]*(len(g)-1-len(f)))

@lru_cache(None)
def cyclotomic(n):
    q=[-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d: continue
        b=cyclotomic(d)
        h=[0]*(len(q)-len(b)+1)
        for i in reversed(range(len(h))):
            h[i]=q[i+len(b)-1]
            for j,v in enumerate(b):
                q[i+j]-=h[i]*v
        assert not any(q)
        q=h
    return q

def factors(n,exponents):
    p=[1]+[0]*(n-1)
    for e in exponents:
        k=e%n
        p=[p[i]+p[(i-k)%n] for i in range(n)]
    return remainder(p,cyclotomic(n))

seed_count=0
with_nonunit=0
for n in range(3,42,2):
    for order in range(1,n+1):
        if n%order: continue
        step=n//order
        for a in range(1,n):
            h=gcd(a,order)
            for s in range(step):
                lhs=factors(n,[a*(s+j*step) for j in range(order)])
                rhs=factors(n,[a*s*(order//h)]*h)
                assert lhs==rhs,(n,order,a,s)
                seed_count+=1
                if h>1: with_nonunit+=1

# Centering, primitivity, coin gcd and the hole-mask/binomial equality at
# all nonidentity characters follow here from literal enumeration, verifying
# the ingredient used to lower-bound each sampled coset's geometric mean.
data={}
for t in [3,5,7,9,11,13]:
    trials=accepted=nonunits=0
    for r in (2,3,4):
        n=(1<<r)+t
        for A in combinations(range(1,(n+1)//2),r):
            trials+=1
            S={0}
            for a in A:
                S|={(x+a)%n for x in S}
            if len(S)!=2**r: continue
            assert all(gcd(a,n)<=t for a in A)
            center=sum(A)*pow(2,-1,n)%n
            holes=sorted((i-center)%n for i in set(range(n))-S)
            assert len(holes)==t and 0 in holes and set(holes)=={(-i)%n for i in holes}
            assert gcd(n,*holes)==1
            for d in range(2,n+1):
                if n%d: continue
                # Multiply by z^center to restore the uncentred hole mask.
                raw=[0]*d
                for h in holes: raw[(h+center)%d]+=1
                L=remainder(raw,cyclotomic(d))
                assert L==tuple(-v for v in factors(d,A))
            accepted+=1
            nonunits+=any(gcd(a,n)>1 for a in A)
    data[t]={'signed_subsets':trials,'exact':accepted,'with_nonunit':nonunits}
print(json.dumps({'cyclotomic_product_identities':seed_count,
                  'identities_with_nontrivial_gcd':with_nonunit,'mask_checks':data},indent=2))
