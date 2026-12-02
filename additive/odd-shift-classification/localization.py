"""Exact cyclic tests of the component-localization argument in odd order."""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
from collections import Counter
import json

@lru_cache(None)
def phi(n):
    dividend=[-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d: continue
        divisor=phi(d)
        quotient=[0]*(len(dividend)-len(divisor)+1)
        for j in reversed(range(len(quotient))):
            z=dividend[j+len(divisor)-1]
            quotient[j]=z
            for i,v in enumerate(divisor):
                dividend[j+i]-=v*z
        assert not any(dividend)
        dividend=quotient
    return tuple(dividend)

@lru_cache(None)
def product(n,terms):
    p=[1]+[0]*(n-1)
    for h in terms:
        p=[p[i]+p[(i-h)%n] for i in range(n)]
    divisor=phi(n)
    while len(p)>=len(divisor):
        a=p.pop()
        for j,v in enumerate(divisor[:-1]):
            p[len(p)-len(divisor)+1+j]-=a*v
    return tuple(p)

def prime(n):
    return n>=2 and all(n%j for j in range(2,1+int(n**.5)))

@lru_cache(None)
def local_step(n,d,e,p,a):
    # Invert (p-I*power-p) on characters of the N-point grid and then
    # multiply the signed shifted-character expression from the localization.
    shift=e*n//d
    weights=Counter()
    seen={}
    orbit=[]
    x=a
    while x not in seen:
        seen[x]=len(orbit)
        orbit.append(x)
        x=p*x%n
    begin=seen[x]
    cycle=len(orbit)-begin
    for i,x in enumerate(orbit):
        w=F(1,p**(i+1))
        if i>=begin:
            w/=1-F(1,p**cycle)
        for j in range(p):
            weights[(x+j*shift)%n]+=w
        weights[p*x%n]-=w
    assert sum(map(abs,weights.values()))<=F(p+1,p-1)
    return weights

one_steps=0
gain_cases=0
multi_steps=0
largest_mass=F(0)
for n in range(3,64,2):
    for d in range(3,n+1,2):
        if n%d: continue
        for e in range(1,d):
            if d%e: continue
            for p in range(3,d//e+1,2):
                if not prime(p) or d%(e*p): continue
                tau=e*n//d
                for a in range(n):
                    for k in range(n):
                        h=d//gcd(k,d)
                        if e*p%h: continue
                        # Crossmultiply the exact shifted binomials.
                        prod=tuple(sorted(((a+j*tau)*k%n for j in range(p))))
                        ref=tuple([a*k%n]*p) if e%h==0 else (p*a*k%n,)
                        assert product(n,prod)==product(n,ref)
                        one_steps+=1
                    terms=Counter({a:F(1)})
                    # Localized rational representation goes from e to d.
                    D=e
                    depth=0
                    while D<d:
                        l=next(v for v in range(3,d//D+1,2) if prime(v) and (d//D)%v==0)
                        out=Counter()
                        for b,c in terms.items():
                            if c:
                                for z,w in local_step(n,d,D,l,b).items(): out[z]+=c*w
                        terms=out
                        D*=l
                        depth+=1
                    largest_mass=max(largest_mass,sum(map(abs,terms.values())))
                    gain_cases+=1
                    multi_steps+=depth>1
print(json.dumps({'exact_one_step_cyclotomic_identities':one_steps,
                  'finite_rational_localizations':gain_cases,'multilevel_localizations':multi_steps,
                  'max_observed_l1':str(largest_mass)},indent=2))
