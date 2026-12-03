"""Check intersections of two different matching fibers for arbitrary finite input cap."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
import json


def main():
    stats=Counter()
    for mask in range(1,1<<13,2):
        points=[i for i in range(13) if mask>>i&1]
        cap=max(Counter(y-x for x,y in combinations(points,2)).values(),default=0)
        pairs=defaultdict(list)
        for x,y in combinations(points,2):
            pairs[x+y].append((x,y))
        for (s,group),(t,other) in combinations(pairs.items(),2):
            if min(len(group),len(other))<2:
                continue
            common=set(x for edge in group for x in edge).intersection(
                x for edge in other for x in edge)
            assert len(common)<=cap
            for j in range(2,len(common)+1):
                for items in combinations(common,j):
                    shared=set(items)
                    inside=sum(set(edge)<=shared for edge in group+other)
                    assert inside <= j-1
                    stats['different_center_intersections']+=1
                    stats['max_intersection']=max(stats['max_intersection'],j)
        stats['integer_parents']+=1
    for k in range(2,101):
        a=Fraction(k,4*k-2)
        eps=Fraction(1,32*k*k)
        for j in range(2,2*k):
            raw=(Fraction(2*k-j+1,2)-(4*k-j-1)*a)
            assert raw == -Fraction((k-1)*(j-1),4*k-2)
            assert raw+(4*k-j-1)*eps < 0
            stats['exponent_tests']+=1
        small_eps=Fraction(1,64*k**3)
        for j in range(2,2*k):
            # Relative exponent numerator in n and b when p=Y^(-a) at distinct centers.
            at_n=Fraction(2*k-j+1,2)-a*(4*k-j-1)
            at_b=Fraction(2*k+j-1,2)-a*(4*k-j-1)
            assert at_n == -Fraction((j-1)*(k-1),4*k-2)
            assert at_b == Fraction((j-1)*(3*k-1),4*k-2)
            assert -Fraction(j-1,4*k-2)+(4*k-j-1)*small_eps<0
            stats['uniform_cross_center_tests']+=1
        for i in range(1,k):
            assert -Fraction(k-i,(4*k-2)*(k-1))+(4*k-2*i-1)*small_eps<0
            stats['uniform_one_center_tests']+=1
        assert -Fraction(1,4*k-2)+(2*k-2)*small_eps<0
    print(json.dumps(dict(stats),sort_keys=True,indent=2))
if __name__=='__main__':
    main()
