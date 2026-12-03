"""Direct gap histograms from ordinary differences in three cyclic constructions."""
from collections import Counter
from itertools import product, combinations
from math import gcd
import json


def primes(n):
    factors=[]
    f=2
    while f*f<=n:
        if n%f==0:
            factors.append(f)
            while n%f==0:
                n//=f
        f+=1
    if n>1:
        factors.append(n)
    return factors


def field(p,d):
    # A monic quadratic or cubic is irreducible precisely when it has no base root.
    a,b=next((a,b) for a in range(p) for b in range(1,p)
             if all((x**d+a*x+b)%p for x in range(p)))
    q=p**d
    one=(1,)+(0,)*(d-1)
    def multiply(x,y):
        terms=[0]*(2*d-1)
        for i,xi in enumerate(x):
            for j,yj in enumerate(y):
                terms[i+j]+=xi*yj
        for i in range(2*d-2,d-1,-1):
            terms[i-d]-=b*terms[i]
            terms[i-d+1]-=a*terms[i]
        return tuple(v%p for v in terms[:d])
    def power(x,n):
        y=one
        while n:
            if n&1:
                y=multiply(y,x)
            x=multiply(x,x)
            n//=2
        return y
    fs=primes(q-1)
    gen=next(x for x in product(range(p),repeat=d) if any(x)
             and all(power(x,(q-1)//s)!=one for s in fs))
    exp=[one]
    for _ in range(q-2):
        exp.append(multiply(exp[-1],gen))
    logs={x:i for i,x in enumerate(exp)}
    assert len(logs)==q-1
    return exp,logs


def produce(family,p):
    if family=='ruzsa':
        v=p*(p-1)
        g=next(x for x in range(1,p) if all(pow(x,(p-1)//s,p)!=1 for s in primes(p-1)))
        points=[t for t in range(v) if t%p==pow(g,t,p)]
        inverse={x%p:x for x in points}
        denominators={}
        for d in range(1,v):
            x,y=pow(g,d,p),d%p
            if x!=1 and y:
                denominators[d]=inverse[y*pow(x-1,-1,p)%p]
        return v,points,denominators
    deg=3 if family=='singer' else 2
    exp,logs=field(p,deg)
    z=len(exp)
    sub=lambda x,y: tuple((a-b)%p for a,b in zip(x,y))
    if family=='singer':
        v=z//(p-1)
        points=[j for j in range(v) if all(sum(c)%p==0 for c in
                    zip(exp[j],exp[p*j%z],exp[p*p*j%z]))]
        den={d:logs[sub(exp[p*d%z],exp[p*p*d%z])]%v for d in range(1,v)}
        return v,points,den
    v=z
    theta=exp[1]
    points=[logs[((theta[0]+i)%p,theta[1])] for i in range(p)]
    delta=logs[sub(theta,exp[p])]
    den={}
    for d in range(1,v):
        if d%(p+1):
            den[d]=(delta + p*logs[sub(exp[0],exp[d])] - d
                    - logs[sub(exp[0],exp[(p-1)*d%v])])%v
    return v,points,den


def check(family,p):
    v,points,den=produce(family,p)
    direct={(x-y)%v:y for x in points for y in points if x!=y}
    assert direct==den and len(direct)==len(points)*(len(points)-1)
    units=[a for a in range(1,v) if gcd(a,v)==1]
    shifts=range(v)
    if p>5:
        units=sorted({units[0],units[len(units)//3],units[-1]})
        shifts=sorted({0,1,v//3,v-1})
    words_checked=gap_checks=affines=0
    sample={}
    for a,b in product(units,shifts):
        inverse=pow(a,-1,v)
        X=sorted((a*t+b-1)%v+1 for t in points)
        B=sorted(y-x for x,y in combinations(X,2))
        occupied=set(B)
        # Endpoints are the actual lower endpoints of positive integer differences.
        for d in range(1,v):
            key=inverse*d%v
            expected=key in den and ((a*den[key]+b-1)%v+1)+d<=v
            assert (d in occupied)==expected
        gaps=Counter(y-x for x,y in zip(B,B[1:]))
        assert sum(gaps.values())==len(B)-1 and sum(g*n for g,n in gaps.items())==B[-1]-B[0]
        for m in range(1,min(6,v-1)+1):
            counts=Counter(tuple(int(i+j in occupied) for j in range(m))
                           for i in range(1,v-m+1))
            assert sum(counts.values())==v-m
            if m>=2:
                assert counts[(1,)+(0,)*(m-2)+(1,)]==gaps[m-1]
                gap_checks+=1
            if family=='singer':
                assert all(counts[w]==counts[tuple(1-c for c in reversed(w))]
                           for w in product((0,1),repeat=m))
            words_checked+=v-m
        if a==1 and b==0:
            sample={str(g):n for g,n in sorted(gaps.items())}
        affines+=1
    return dict(family=family,p=p,cyclic_modulus=v,denominator_pairs=len(den),
                affine_lifts=affines,word_starts=words_checked,gap_word_equalities=gap_checks,
                ordinary_gap_histogram_for_identity_lift=sample)


if __name__=='__main__':
    results=[check(f,p) for f in ('singer','bose','ruzsa') for p in (3,5,7,11,13,17)]
    print(json.dumps(results,indent=2))
