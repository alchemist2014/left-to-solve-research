"""Reconcile the new theorem with the archived list from the preceding section."""
import json
from pathlib import Path
from itertools import product
from math import gcd, isqrt

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def split(P,Q):
    # Test the one-prime-power form without any slope calculation.
    for p in range(2,P+1):
        if P%p:continue
        a=b=0
        while P%p==0:
            P//=p
            a+=1
        if P!=1:return None
        while Q%p==0:
            Q//=p
            b+=1
        for q in range(2,Q+1):
            if Q%q:continue
            h=0
            while Q%q==0:
                Q//=q
                h+=1
            if Q==1 and b>=2 and prime(q) and p<q and p**(b-2)<q**h<p**b:
                assert b//gcd(a,b)%2==0
                return [p,a,b,q,h]
            return None
        return None

old=json.loads((Path(__file__).resolve().parent.parent/'rays/results.json').read_text())
source=old['extra']['unresolved_by_these_tests']
assert len(source)==56
hits=[]
residual=[]
for P,Q in source:
    key=split(P,Q) or split(Q,P)
    if key:hits.append(dict(pair=[P,Q],p_a_b_q_h=key))
    else:residual.append([P,Q])
direct=sorted(sorted([2**a,16*q]) for a,q in product((1,2,3,5,6,7),(5,7,9,11,13)))
assert direct==[r['pair'] for r in hits]
assert len(hits)==30 and len(residual)==26
print(json.dumps(dict(covered=hits,remaining=residual,count=len(residual)),indent=2))
