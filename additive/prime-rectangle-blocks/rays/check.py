"""Finite checks of the orientation obstruction. Python 3.9+."""
from math import gcd
from fractions import Fraction
from itertools import product
from collections import Counter
import json

def masks():
    n=Counter()
    for r,s in product(range(2,8),repeat=2):
        for u,v in product(range(r), repeat=2):
            if u==v: continue
            x0=[int(i%r==u) for i in range(4*r)]
            x1=[int(i%r==v) for i in range(4*r)]
            for i in range(4*r):
                # g(i,0) lies in X0(i), g(i,s) lies in X1(i).
                choices=[(a,b) for a,b in product(range(2),repeat=2)
                         if a<=x0[i] and b<=x1[i] and a-b==x0[i]-x1[i]]
                assert choices==[(x0[i],x1[i])]
            assert all(sum(x0[j:j+r])==1 for j in range(3*r))
            n['different_phase_pairs']+=1
            n['positions']+=4*r
        # A common phase allows both values at its active position.
        choices=[(a,b) for a,b in product(range(2),repeat=2) if a==b]
        assert len(choices)==2
        n['same_phase_controls']+=1
    return dict(n)

def saturation():
    # Test the full-line inverse in two coordinates against the 1-d
    # quotient at all nonnegative points with the specified cutoff margin.
    cts=Counter()
    L=2
    for a,c,r in product(range(1,5),range(1,5),range(2,6)):
        for seed in range(4):
            def m(x,y):
                if min(x,y)<-L:return 0
                return 1+(seed+1)*max(0,-x)+max(0,-y)**2
            def rec(x,y):
                if min(x,y)<-L:return 0
                return m(x-(r-1)*a,y-(r-1)*c)-sum(
                    rec(x-j*a,y-j*c) for j in range(1,r))
            from functools import lru_cache
            rec=lru_cache(None)(rec)
            for x in range(50):
                D=(x+L)//a
                ans=sum(m(x-h*a,0)*(int(h%r==r-1)-int(h%r==0))
                        for h in range(1,D+1))
                for j in range(3):
                    y=D*c+j
                    assert rec(x,y)==ans
                    cts['saturated']+=1
                if D*c>0 and rec(x,D*c-1)!=ans:cts['outside_margin_disagreements']+=1
            rec.cache_clear()
    assert cts['outside_margin_disagreements']>0
    return dict(cts)

def orbits():
    counts=Counter()
    for s,d,c in product(range(2,10),range(1,26),range(26)):
        # Construct a period s*d binary sequence with one active level per
        # residue mod d, forced to include a whole c-orbit, when possible.
        M=s*d
        orbit={i*c%M for i in range(M)}
        possible=len({x%d for x in orbit})==len(orbit)
        assert possible==(c//gcd(c,d)%s==0)
        if possible:
            mask=orbit|{t for t in range(d) if all(j%d!=t for j in orbit)}
            assert all(sum((x+k*d)%M in mask for k in range(s))==1 for x in range(M))
            counts['feasible']+=1
        else:counts['inconsistent']+=1
        counts['tested']+=1
    return dict(counts)

def factoring(u):
    F={}
    k=2
    while k*k<=u:
        while u%k==0:
            F[k]=F.get(k,0)+1
            u//=k
        k+=1
    if u>1:F[u]=1
    return F

def classify(P,Q):
    p,q=factoring(P),factoring(Q)
    S=set()
    for t in p.keys()|q.keys():
        a,b=p.get(t,0),q.get(t,0)
        g=gcd(a,b)
        S.add((a//g,b//g))
    return S

def survey():
    cnt=Counter()
    for P in range(2,257):
        for Q in range(P+1,257):
            S=classify(P,Q)
            if len(S)==1:
                cnt['one_slope']+=1
                continue
            tests=[b%2==0 and c%2==0 for (a,b),(c,d) in product(S,repeat=2)
                   if a*d>b*c]
            passes=all(tests)
            if len(S)>2:assert not passes
            if passes:
                assert len(S)==2
                if gcd(P,Q)==1:cnt['coprime']+=1
                else:cnt['overlap_passes_orientations']+=1
            elif all(a%2==0 or b%2==0 for a,b in S):
                cnt['passes_one_prime_fails_pair']+=1
            else:
                cnt['fails_one_prime_and_pair']+=1
    assert sum(cnt.values())==255*254//2
    return dict(cnt)

def remaining():
    # Test the extra sufficiency criteria only on independent bases which
    # are not coprime and pass the ordered test. D,E are coprime here.
    hits=Counter()
    missed=[]
    for P in range(2,257):
        for Q in range(P+1,257):
            S=classify(P,Q)
            if len(S)!=2 or gcd(P,Q)==1: continue
            (a,b),(c,d)=sorted(S,key=lambda t: Fraction(t[1],t[0]) if t[0] else 100)
            assert a*d>b*c
            if b%2 or c%2: continue
            p,q=factoring(P),factoring(Q)
            D,E=1,1
            for t in p.keys()|q.keys():
                x,y=p.get(t,0),q.get(t,0)
                g=gcd(x,y)
                if (x//g,y//g)==(a,b):D*=t**g
                else:E*=t**g
            assert P==D**a*E**c and Q==D**b*E**d and gcd(D,E)==1
            prime=lambda t: list(factoring(t))==[t]
            if D**a>E**c and E**d>D**b:
                hits['cone_including_wedge']+=1
            elif (c==0 and d==1 and len(factoring(D))==1 and prime(E) and E<min(factoring(D))**2) or (
                  b==0 and a==1 and len(factoring(E))==1 and prime(D) and D<min(factoring(E))**2):
                hits['extra_digit']+=1
            else:missed.append([P,Q])
    assert sum(hits.values())+len(missed)==252
    # Independently enumerate the reduced exponents and coprime factors,
    # with no prime decomposition or sorting of ratios.
    generated={}
    prime2=lambda u: all(u%t for t in range(2,u))
    powers={t**k:t for t in range(2,257) if prime2(t) for k in range(1,9) if t**k<=256}
    for a,d in product((1,3,5,7),repeat=2):
        for b,c in product((0,2,4,6,8),repeat=2):
            if a*d<=b*c or b+c==0 or gcd(a,b)!=1 or gcd(c,d)!=1:continue
            for D in range(2,257):
                if D**max(a,b)>256:break
                for E in range(2,257):
                    P,Q=D**a*E**c, D**b*E**d
                    if max(P,Q)>256:break
                    if P>=Q or gcd(D,E)>1:continue
                    assert (P,Q) not in generated
                    cone=P<D**(2*a) and Q<E**(2*d)
                    digit=(not c and d==1 and prime2(E) and E<powers.get(D,0)**2) or (
                         not b and a==1 and prime2(D) and D<powers.get(E,0)**2)
                    generated[P,Q]='cone_including_wedge' if cone else 'extra_digit' if digit else 'rest'
    assert len(generated)==252
    assert Counter(v for v in generated.values() if v!='rest')==hits
    assert sorted(k for k,v in generated.items() if v=='rest')==[tuple(m) for m in missed]
    return dict(additional=dict(hits),unresolved_by_these_tests=missed,count=len(missed))


print(json.dumps(dict(extra=remaining(),phases=masks(),inverse=saturation(),orbits=orbits(),pairs=survey()),indent=2))
