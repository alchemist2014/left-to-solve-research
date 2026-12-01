"""Check the finite harmonic inequality and its counting steps by exact arithmetic."""
from bisect import bisect_right
from fractions import Fraction
from itertools import combinations_with_replacement
import json


def normalized_rulers(max_span):
    def visit(a,diffs):
        if len(a)>=3:
            yield a,diffs
        for x in range(a[-1]+1,max_span+1):
            extra={x-y for y in a}
            if not diffs & extra:
                yield from visit(a+(x,),diffs | extra)
    return visit((0,),set())


def verify(a,differences,harmonic):
    n,d=len(a),a[-1]
    sums={x+y for x,y in combinations_with_replacement(a,2)}
    assert len(sums)==n*(n+1)//2
    positive=sorted(differences)
    peak=max(y-x for x,y in zip(positive,positive[1:]))
    for h in range(1,d//2+1):
        m=d//(2*h)
        energy=0
        for j in range(1,m+1):
            length=j*h
            low=sum(x<length for x in a)
            high=sum(x>d-length for x in a)
            count=len(positive)-bisect_right(positive,d-length)
            assert length<=peak*count and count<=low*high
            left_bin=sum(length-h<=x<length for x in a)
            right_bin=sum(d-length<x<=d-length+h for x in a)
            energy+=(left_bin+right_bin)**2
        assert energy<=2*(n+2*h-2)
        H=harmonic[m]
        assert peak*2*(n+2*h-2)*H >= h*(H+1)**2
    return d//2


def main():
    limit=28
    harmonic=[Fraction(0)]
    for i in range(1,limit//2+1):
        harmonic.append(harmonic[-1]+Fraction(1,i))
    counts={}
    instances=0
    for a,diffs in normalized_rulers(limit):
        counts[len(a)]=counts.get(len(a),0)+1
        instances+=verify(a,diffs,harmonic)
    return dict(maximum_span=limit,minimum_cardinality=3,normalized_rulers=sum(counts.values()),
                by_cardinality=counts,admissible_ruler_and_bin_width_pairs=instances)


if __name__=='__main__':
    print(json.dumps(main(),indent=2))
