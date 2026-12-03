"""Exact finite checks for extraction from integer sets with differences at most twice."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
import json


def admissible(points):
    return all(v <= 2 for v in Counter(b-a for a,b in combinations(points,2)).values())


def inspect(points, stats, all_cutoffs):
    matched = defaultdict(list)
    for a,b in combinations_with_replacement(points,2):
        matched[a+b].append((a,b))
    fibers = {s: frozenset(x for pair in pairs for x in pair) for s,pairs in matched.items()}
    assert sum(len(f)**2 for f in fibers.values()) <= 3*len(points)**2
    pair_centers = defaultdict(list)
    for s,f in fibers.items():
        left = sorted(a for a,b in matched[s] if a<b)
        assert len({b-a for a,b in combinations(left,2)}) == len(left)*(len(left)-1)//2
        for pair in combinations(sorted(f),2):
            pair_centers[pair].append(s)
    for pair,centers in pair_centers.items():
        assert len(centers)<=2 and sum(pair) in centers
    for cutoff in range(1,len(points)+2) if all_cutoffs else (4,8,16):
        heavy = [s for s,f in fibers.items() if len(f)>=cutoff]
        incidence = Counter(x for s in heavy for x in fibers[s])
        shared = {x for x,v in incidence.items() if v>=2}
        kept = set(points).difference(shared)
        # Delete one endpoint only when both survive; fixed points may remain.
        for s in heavy:
            for a,b in matched[s]:
                if a!=b and a in kept and b in kept:
                    kept.remove(b)
        assert 2*len(kept)>=len(points)-len(shared)
        assert len(shared)<=len(heavy)*(len(heavy)-1)
        assert all(sum(a in kept and b in kept for a,b in pairs)<=1
                   for s,pairs in matched.items() if s in heavy)
        stats["prunings"] += 1
    for k in (2,3,4):
        edges = []
        for s,pairs in matched.items():
            for selection in combinations(pairs,k):
                f = frozenset(x for pair in selection for x in pair)
                assert len(f) in (2*k-1,2*k)
                if len(f)==2*k:
                    edges.append((s,f))
        for (s,e),(t,f) in combinations(edges,2):
            j = len(e&f)
            if s==t:
                assert j%2==0 and j<=2*k-2
            elif j>=2:
                assert j==2 and sum(e&f) in (s,t)
            stats["edge_pair_tests"]+=1
        stats["full_edges"]+=len(edges)
    stats["parents"]+=1


def main():
    stats=Counter()
    for mask in range(1,1<<15,2):  # all representatives of diameter <=14, translated to minimum zero
        points=[i for i in range(15) if (mask>>i)&1]
        if admissible(points):
            inspect(points,stats,True)
    # Symmetrized dissociated base: high multiplicity at the origin and n/2 Sidon half.
    for n in (5,7,9):
        points=sorted(y for i in range(n) for y in (5**i,-5**i))
        assert admissible(points)
        inspect(points,stats,False)
    for k in range(2,101):
        a=Fraction(k,4*k-2)
        delta=Fraction(1,16*k*k)
        assert (k-1)/2-(2*k-2)*a+(2*k-2)*delta < 0
        for j in range(1,k):
            assert Fraction(j-k,4*k-2)+(4*k-2*j-1)*delta < 0
        stats["symbolic_parameter_examples"]+=1
    print(json.dumps(dict(stats),indent=2,sort_keys=True))

if __name__=="__main__":
    main()
