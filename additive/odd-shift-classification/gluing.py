"""Exact rational gluing replay with finite-field squared binomial products."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from math import lcm
import json

def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]

def isprime(n):
    return n>1 and all(n%i for i in range(2,int(n**0.5)+1))

def field(n):
    p=1+2*n
    while not isprime(p): p+=2*n
    for x in range(2,p):
        root=pow(x,(p-1)//n,p)
        if all(pow(root,d,p)!=1 for d in divisors(n)[:-1]): return p,root
    raise ArithmeticError(n)

def labels(n,d):
    @lru_cache(maxsize=None)
    def row(e,a):
        if e==d: return {a:Fraction(1)}
        ell=next(i for i in divisors(d//e) if isprime(i))
        c=n//d*e
        positions={}
        orbit=[]
        v=a
        while v not in positions:
            positions[v]=len(orbit)
            orbit.append(v)
            v=v*ell%n
        start=positions[v]
        repeat=len(orbit)-start
        coeff=defaultdict(Fraction)
        for i,v in enumerate(orbit):
            w=Fraction(1,ell**(i+1))
            if i>=start: w/=1-Fraction(1,ell**repeat)
            for j in range(ell):
                for b,s in row(e*ell,(v+j*c)%n).items(): coeff[b]+=s*w
            for b,s in row(e*ell,v*ell%n).items(): coeff[b]-=s*w
        coeff={b:s for b,s in coeff.items() if s}
        bound=Fraction(1); m=d//e
        for l in divisors(m):
            if not isprime(l): continue
            while m%l==0:
                m//=l; bound*=Fraction(l+1,l-1)
        assert sum(map(abs,coeff.values()))<=bound
        return coeff
    return row

nrows=tests=0
largest_den=largest_terms=0
for n in list(range(3,48,2))+[63,75,81]:
    mod,root=field(n)
    atom=[(1+pow(root,a,mod))*(1+pow(root,-a,mod))%mod for a in range(n)]
    assert all(atom)
    for d in divisors(n):
        row=labels(n,d)
        for e in divisors(d):
            for a in range(n):
                coeff=row(e,a); nrows+=1
                denominator=lcm(*(v.denominator for v in coeff.values()))
                largest_den=max(largest_den,denominator)
                largest_terms=max(largest_terms,len(coeff))
                for k in range(n):
                    expected=pow(atom[a*k%n],denominator,mod) if k*e%d==0 else 1
                    check=1
                    for b,v in coeff.items():
                        check=check*pow(atom[b*k%n],int(denominator*v),mod)%mod
                    assert expected==check,(n,d,e,a,k)
                    tests+=1
print(json.dumps(dict(rational_rows=nrows,finite_field_evaluations=tests,
                    largest_denominator=largest_den,largest_terms=largest_terms),indent=2))
