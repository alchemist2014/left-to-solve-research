"""Exhaustive shift-four projection check, no external libraries."""
from collections import Counter
from itertools import combinations
from math import gcd
import json

def assess(n):
    N=(1<<n)+4
    q=N//4
    mask=(1<<N)-1
    closed={frozenset(min(a,q-a) for a in ((u<<i)%q for i in range(n-2)))
            for u in range(1,q) if gcd(u,q)==1}
    counts=Counter()
    for A in combinations(range(1,1+N//2),n):
        bits=1
        for a in A:
            new=((bits<<a)&mask)|(bits>>(N-a))
            if bits&new:break
            bits|=new
        else:
            counts['exact']+=1
            H=[j for j in range(N) if not bits>>j&1]
            proj=Counter(x%q for x in H)
            assert any(Counter((v,(v+b)%q,(v+c)%q,(v+b+c)%q))==proj
                       for v in proj for b in {(v2-v)%q for v2 in proj}
                       for c in {(v2-v)%q for v2 in proj})
            S={min(j%q,-j%q) for j in A}
            contained=any(o<=S for o in closed)
            counts['with_full_projected_orbit' if contained else 'without_full_projected_orbit']+=1
            if n>=8:assert contained
    return dict(n=n,modulus=N,odd_quotient=q,**counts)
print(json.dumps([assess(n) for n in range(3,7)],indent=2))
