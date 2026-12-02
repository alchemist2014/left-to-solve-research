"""Exact tests of component counts and primitive cyclic sampling meshes."""
from collections import Counter
from itertools import product,combinations
from math import gcd,lcm,prod,isqrt
import json

def cyclic_subgroup(v,moduli):
    order=lcm(*(m//gcd(a,m) for a,m in zip(v,moduli)))
    return frozenset(tuple(i*a%m for a,m in zip(v,moduli)) for i in range(order))

def main():
    stats=Counter()
    for D in [(1,), (3,), (5,), (9,), (3,3), (3,5)]:
        elems=list(product(*(range(d) for d in D)))
        components={cyclic_subgroup(v,D) for v in elems}
        for N in range(3,36,2):
            outside={cyclic_subgroup((i,)+v,(N,)+D) for i in range(N) for v in elems if lcm(N//gcd(i,N),*(d//gcd(j,d) for d,j in zip(D,v)))==N}
            split=Counter(frozenset(tuple(z[1:]) for z in group) for group in outside)
            for E in components:
                assert split[E]<=len(E)
            assert len(outside)<=sum(map(len,components))
            stats['finite_component_orders']+=1
            stats['finite_component_subgroups']+=len(outside)
    for N in range(9,54,2):
        for H in combinations(range(1,N//2+1),3):
            if gcd(*H,N)!=1:continue
            # Primitive holes give order N; for each nontrivial point of short
            # Euclidean height, the generated fiber order is N/gcd(N,g).
            for j in range(1,N):
                a=[(x*j+N//2)%N-N//2 for x in H]
                if max(map(abs,a))**3>8*N*N: continue
                g=gcd(*a)
                d=gcd(N,g)
                assert N//gcd(j,N)==N//d
                b=[x//g for x in a]
                assert gcd(*b)==1
                vals=[x for x in b if x]
                if len(vals)==2 and abs(vals[0])==abs(vals[1]):
                    ids=[k for k,v in enumerate(b) if v]
                    i,k=ids
                    ratio=(H[i]*(1 if b[i]>0 else -1)-H[k]*(1 if b[k]>0 else -1))%N
                    assert j*ratio%N==0 and N//gcd(ratio,N)%2==1
                    stats['two_frequency_cancellations']+=1
                stats['short_point_fibers']+=1
    print(json.dumps(dict(sorted(stats.items())),indent=2))
if __name__=='__main__':
    main()
