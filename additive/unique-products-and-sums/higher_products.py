"""Independent finite test on ordinary integers, with repeated factors and several faces."""
from collections import Counter
from itertools import combinations_with_replacement
from math import prod
import json


def valuation(n):
    out=[]
    for p in (2,3,5,7,11):
        exponent=0
        while n%p==0:
            exponent+=1
            n//=p
        out.append(exponent)
    assert n==1
    return out


primes_table={n:valuation(n) for n in range(1,13)}
reports=[]
for h in (2,3,4,5):
    aggregate=Counter()
    for mask in range(1,1<<12):
        marks=[n for n in range(1,13) if mask & 1<<(n-1)]
        bottom=marks[0]
        counts=Counter()
        second_descent=set()
        for factors in combinations_with_replacement(marks,h):
            n=prod(factors)
            counts[n]+=1
            if sum(t>bottom for t in factors)>=2:
                second_descent.add((n,factors[-1]))
        for t in marks:
            anchored=bottom**(h-1)*t
            if counts[anchored]>1:
                assert any(n==anchored and largest<t for n,largest in second_descent)
                aggregate['nonunique_anchors']+=1
        for direction in ((1,1,1,1,1),(1,-1,0,0,0),(0,1,-2,1,1)):
            heights={t:sum(i*j for i,j in zip(direction,primes_table[t])) for t in marks}
            lowest=min(heights.values())
            face=[t for t in marks if heights[t]==lowest]
            face_counts=Counter(prod(terms) for terms in combinations_with_replacement(face,h))
            assert all(counts[n]==count for n,count in face_counts.items())
            aggregate['face_totals']+=len(face_counts)
        aggregate['sets']+=1
        aggregate['multisets']+=sum(counts.values())
    reports.append(dict(h=h,**dict(aggregate)))
print(json.dumps(reports,indent=2))
