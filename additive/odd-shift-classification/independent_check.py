"""Exact checks of independent inputs to the asymptotic prime-shift proof."""
from itertools import combinations
from math import gcd, comb
import json

def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]

def poly_quotient(f,g):
    rem=f[:]
    out=[0]*(len(f)-len(g)+1)
    for j in reversed(range(len(out))):
        c=rem[j+len(g)-1]
        out[j]=c
        for i,v in enumerate(g): rem[i+j]-=v*c
    assert not any(rem)
    return out

def compatible(f,g,phi):
    work=[a-b for a,b in zip(f,g)]
    for j in reversed(range(len(work)-len(phi)+1)):
        c=work[j+len(phi)-1]
        for i,v in enumerate(phi): work[j+i]-=c*v
    return not any(work)

def rotate(coeff,a):
    a%=len(coeff)
    return coeff[-a:]+coeff[:-a] if a else coeff[:]

def binomial_norm(m,a,d,s,phi):
    q=m//d
    h=gcd(a,q)
    u=[1]+[0]*(m-1)
    for j in range(q):
        high=rotate(u,a*(s+d*j))
        u=[a+b for a,b in zip(u,high)]
    v=[0]*m
    for j in range(h+1): v[j*a*s*(q//h)%m]+=comb(h,j)
    assert compatible(u,v,phi)
    return 1

def exact(m,coins):
    bits={0}
    for a in coins:
        other={(x+a)%m for x in bits}
        if other&bits: return
        bits.update(other)
    return bits

def check_system(m,t,coins,sums):
    center=sum(coins)*pow(2,-1,m)%m
    holes={(x-center)%m for x in range(m) if x not in sums}
    assert len(holes)==t and 0 in holes and holes=={(-z)%m for z in holes}
    assert gcd(m,*holes)==1
    for a in coins: assert gcd(a,m)<=t
    for p in divisors(m):
        if p<=1 or any(p%d==0 for d in range(2,int(p**.5)+1)): continue
        k=sum(a%p==0 for a in coins)
        if k: assert 2**k<=t
    return 1

cyclo={}
for m in range(1,81):
    f=[-1]+[0]*(m-1)+[1]
    for d in divisors(m)[:-1]: f=poly_quotient(f,cyclo[d])
    cyclo[m]=f
norms=0
for m in range(3,80,2):
    for d in divisors(m):
        # Sample all starts for proper nontrivial subgroups, otherwise two.
        for s in range(d if d<m else 2):
            for a in range(m):
                norms+=binomial_norm(m,a,d,s,cyclo[m])
systems=0
exact_counts={}
for t in (3,5,7,9,11,13,17,19):
    for n in (2,3,4,5):
        m=(1<<n)+t
        count=0
        for coins in combinations(range(1,(m+1)//2),n):
            sums=exact(m,coins)
            if sums: count+=check_system(m,t,coins,sums)
        exact_counts[f'{t},{n}']=count
        systems+=count
print(json.dumps({'cyclotomic_coset_norm_identities':norms,
                  'exact_signed_systems':systems,'counts_by_shift_rank':exact_counts},indent=2))
