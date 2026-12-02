"""Count nonzero coset leaders at or above a threshold by a finite word automaton."""
from collections import Counter
from math import gcd


def leader_count(q, m, bound):
    limit=q**m+1
    if not 1<=bound<=limit: raise ValueError("threshold outside positive range")
    if bound*2>limit:return 0
    def digits(value):
        result=[]
        for _ in range(m):
            value,r=divmod(value,q)
            result.append(r)
        return tuple(reversed(result))
    lower=digits(bound-1)
    upper=tuple(q-1-d for d in lower)
    prefixes={w[:k] for w in (lower,upper) for k in range(m)}
    states=sorted(prefixes)
    index={x:i for i,x in enumerate(states)}
    reflect=[index[tuple(q-1-d for d in s)] for s in states]
    transitions=[]
    for s in states:
        arcs=Counter()
        for digit in range(q):
            extended=s+(digit,)
            ends=[extended[j:] for j in range(len(extended))]
            if any(w<lower[:len(w)] or w>upper[:len(w)] for w in ends):continue
            nxt=next((x for x in ends if x in prefixes),())
            arcs[index[nxt]]+=1
        transitions.append(arcs)
    ds=Counter(gcd(j,2*m) for j in range(2*m))
    lengths={d//2 for d in ds if m%d}
    twisted=Counter()
    for start in range(len(states)):
        distribution={start:1}
        for ell in range(1,m+1):
            following=Counter()
            for prev,ways in distribution.items():
                for nex,mult in transitions[prev].items():following[nex]+=ways*mult
            distribution=following
            if ell in lengths:twisted[ell]+=distribution[reflect[start]]
    total=sum(mult*(twisted[d//2] if m%d else q%2) for d,mult in ds.items())
    assert total%(2*m)==0
    return total//(2*m)
