"""Independent exhaustive search on finite rings, bypassing the matching reduction."""
from itertools import combinations
from collections import defaultdict,Counter
from math import gcd
import json

def triples(q):
    for a,b in combinations(range(q),2):
        c=(-a-b)%q
        if c>b: yield a,b,c

def quadruples(q):
    for a,b,c in combinations(range(q),3):
        d=(-a-b-c)%q
        if d>c and all((i+j)%q for i,j in combinations((a,b,c,d),2)):
            yield a,b,c,d

def masks(q):
    reference={(tuple(sorted(a*u%q for a in (-6,2,4))),
                tuple(sorted(b*u%q for b in (-7,-1,3,5))))
               for u in range(1,q) if gcd(u,q)==1}
    reference={p for p in reference if len(set(p[0]))==3 and len(set(p[1]))==4}
    by_moment=defaultdict(list)
    for Z in quadruples(q):
        by_moment[3*sum(y**3 for y in Z)%q].append(Z)
    tested=matches=0
    actual=set()
    for X in triples(q):
        for Z in by_moment[4*sum(x**3 for x in X)%q]:
            if gcd(q,*X,*Z)>1:continue
            tested+=1
            diffs=Counter((x-y)%q for x in X for y in Z)
            if any(v!=diffs.get(-a%q,0) for a,v in diffs.items()):continue
            actual.add((X,Z));matches+=1
    assert actual==reference,(q,actual-reference,reference-actual)
    return {'modulus':q,'tested_after_moment_filter':tested,'primitive_symmetric_pairs':matches}

def exact_representatives(n):
    N=(1<<n)+6
    model=[1<<i for i in range(n)]
    data=[]
    for inds in [[n-1],[n-2,n-1]]:
        A=[v+(j in inds) for j,v in enumerate(model)]
        units=[j for j in range(N) if gcd(j,N)==1]
        signed={tuple(sorted(min(a*u%N,-a*u%N) for a in A)) for u in units}
        assert len(signed)==len(units)//2
        for a in signed:
            sums={0}
            for u in a:
                new={(x+u)%N for x in sums}
                assert sums.isdisjoint(new)
                sums.update(new)
            assert len(sums)==1<<n and N//2 not in a
            assert sum(x%2 for x in a)==len(inds)+1
        data.append(len(signed))
    return {'n':n,'signed_unit_orbits_tested':data}

print(json.dumps({'direct_masks':[masks(q) for q in (11,13,17,19,25,35,49,55,65,67)],
                  'model_checks':[exact_representatives(n) for n in range(4,11)]},indent=2))
