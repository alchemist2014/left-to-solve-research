"""Certify the matching linear systems using determinantal divisors, not a Smith routine."""
from fractions import Fraction as F
from itertools import combinations,permutations
from math import gcd,lcm
from functools import reduce
from collections import Counter
import json

def pairings(mask):
    if not mask:
        yield ()
        return
    a=mask&-mask
    rest=mask^a
    b=rest
    while b:
        bit=b&-b
        for p in pairings(rest^bit):yield ((a.bit_length()-1,bit.bit_length()-1),)+p
        b^=bit

def det(B):
    if not B:return 1
    B=[r.copy() for r in B]; sign=1;prev=1
    for j in range(len(B)-1):
        h=next((i for i in range(j,len(B)) if B[i][j]),None)
        if h is None:return 0
        if h!=j:B[j],B[h]=B[h],B[j];sign=-sign
        for i in range(j+1,len(B)):
            for k in range(j+1,len(B)):
                B[i][k]=(B[i][k]*B[j][j]-B[i][j]*B[j][k])//prev
        prev=B[j][j]
    return sign*B[-1][-1]

def divisor(B,k):
    g=0
    for I in combinations(range(len(B)),k):
        for J in combinations(range(len(B[0])),k):
            g=gcd(g,det([[B[i][j] for j in J] for i in I]))
            if g==1:return 1
    return g

def kernel(B):
    R=[[F(z) for z in row] for row in B]
    pivot=[];i=0
    for j in range(5):
        h=next((h for h in range(i,len(R)) if R[h][j]),None)
        if h is None:continue
        R[i],R[h]=R[h],R[i]
        R[i]=[v/R[i][j] for v in R[i]]
        for h in range(len(R)):
            if h!=i:
                t=R[h][j];R[h]=[a-t*b for a,b in zip(R[h],R[i])]
        pivot.append(j);i+=1
    out=[]
    for j in set(range(5))-set(pivot):
        v=[F(0)]*5;v[j]=1
        for i,k in enumerate(pivot):v[k]=-R[i][j]
        out.append(v)
    return out

def add(a,b):return tuple(x+y for x,y in zip(a,b))
def minus(a,b):return tuple(x-y for x,y in zip(a,b))
def scalar(a,b):return sum(x*y for x,y in zip(a,b))

X=[(1,0,0,0,0),(0,1,0,0,0),(-1,-1,0,0,0)]
Z=[(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1),(0,0,-1,-1,-1)]
terms=[minus(x,z) for x in X for z in Z]
bad=[minus(a,b) for K in (X,Z) for a,b in combinations(K,2)]+[add(a,b) for a,b in combinations(Z,2)]
perms=[tuple(4*a[i//4]+b[i%4] for i in range(12)) for a in permutations(range(3)) for b in permutations(range(4))]
seen=set();full=set();deficient=set();types=Counter();kept=set();sizes=[]; labeled_survivors=0
for p in pairings((1<<12)-1):
    if p in seen:continue
    orbit={tuple(sorted((min(g[a],g[b]),max(g[a],g[b])) for a,b in p)) for g in perms}
    seen.update(orbit);sizes.append(len(orbit))
    B=[add(terms[a],terms[b]) for a,b in p]
    K=kernel(B);r=5-len(K)
    last=divisor(B,r)//divisor(B,r-1)
    while last%2==0:last//=2
    while last%3==0:last//=3
    (deficient if K else full).add(last)
    if not K or any(all(scalar(eq,v)==0 for v in K) for eq in bad):continue
    types[len(K)]+=1; labeled_survivors+=len(orbit)
    assert len(K)==1
    v=K[0];scale=lcm(*(F(x).denominator for x in v))
    v=[int(x*scale) for x in v]
    g=reduce(gcd,v);v=[x//g for x in v]
    kept.add(min((tuple(sorted(s*scalar(x,v) for x in X)),tuple(sorted(s*scalar(z,v) for z in Z))) for s in (-1,1)))
assert len(seen)==10395 and len(sizes)==122 and full=={1,5,7} and deficient=={1}
assert types=={1:2} and kept=={((-6,2,4),(-7,-1,3,5))}
print(json.dumps({'matchings':len(seen),'orbits':len(sizes),'full':sorted(full),'deficient':sorted(deficient),'surviving_rank_four_orbits':types[1],'labeled_survivors':labeled_survivors,'shape':sorted(kept)},indent=2))
