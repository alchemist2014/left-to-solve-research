"""Enumerate canonical carry profiles and deduplicate signed orbits by unit anchoring."""
from fractions import Fraction
from functools import lru_cache
from math import gcd
import json

@lru_cache(maxsize=None)
def paths(state):
    if max(state)==1: return [()]
    out=[]
    for w in range(1,min(c for c in state if c%2)+1,2):
        children=[]
        for c in state:
            half=w if c%2 else 0
            children.extend(x for x in ((c-half)//2,(c+half)//2) if x)
        nxt=tuple(sorted(children))
        if nxt==state: continue
        out.extend(((w, len(set(state))==1 and len(state)>1,state[0]),)+later for later in paths(nxt))
    return out

def classes(t,n):
    mod=(1<<n)+t
    result={}
    for path in paths((t,)):
        # A mass with Ω(t)=2 can have just one strict intermediate station.
        if len(path)>n: continue
        station=[i for i,(_,here,_) in enumerate(path) if here]
        assert len(station)<=1
        for repeats in range(n-len(path)+1) if station else [0]:
            letters=[]
            for i,(w,_,v) in enumerate(path):
                if station and i==station[0]: letters.extend([v]*repeats)
                letters.append(w)
            letters.extend([1]*(n-len(letters)))
            vals=[(w<<j)%mod for j,w in enumerate(letters)]
            def anchor(x):
                inv=pow(x,-1,mod)
                y=[a*inv%mod for a in vals]
                return tuple(sorted(min(v,mod-v) for v in y))
            signatures=[anchor(v) for v in vals if gcd(v,mod)==1]
            rep=min(signatures)
            h=signatures.count(rep)
            if rep in result: assert result[rep]==h
            result[rep]=h
    return sum((Fraction(1,v) for v in result.values()),Fraction()),len(result)

data={}
for t in (9,15):
    rows=[]
    for n in (12,13,14,15,16,17,18,19,24,25,30,31,42,43):
        weight,count=classes(t,n)
        predicted=Fraction(n+21,2) if t==9 else 3*n+46
        assert predicted==weight,(n,t,predicted,weight)
        rows.append(dict(rank=n,classes=count,weight=str(weight)))
    data[t]=rows
print(json.dumps(data,indent=2))
