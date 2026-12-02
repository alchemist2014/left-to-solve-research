"""Independent enumeration for fixed-shift split chains and even parity lifts."""
from itertools import combinations, product
from math import gcd
from collections import Counter
import json


def partition(n, k):
    for cuts in combinations(range(1,n),k-1):
        edges=(0,)+cuts+(n,)
        yield tuple(r-l for l,r in zip(edges,edges[1:]))


def divisors(t):
    if t==1:
        yield (1,)
        return
    for f in range(1,t):
        if t%f==0:
            for tail in divisors(f):
                yield (t,)+tail


def subset_sums(A,N):
    mask=1
    cap=(1<<N)-1
    for c in A:
        c%=N
        shifted=(mask<<c) & cap | mask>>(N-c)
        if mask & shifted:
            return False
        mask|=shifted
    return mask.bit_count()==1<<len(A)


def quotient(z,N):
    v=z%N
    return min(v,N-v)


def paths(vertices,N):
    succ={x:quotient(2*x,N) for x in vertices if quotient(2*x,N) in vertices}
    starts=vertices-set(succ.values())
    result=[]
    covered=set()
    for x in starts:
        count=0
        while x in vertices:
            assert x not in covered
            covered.add(x)
            count+=1
            x=succ.get(x)
        result.append(count)
    assert covered==vertices
    return sorted(result)


def signed_keys(A,N):
    for signs in product((1,-1),repeat=len(A)):
        yield tuple(sorted((c*e)%N for c,e in zip(A,signs)))


def check():
    stats=Counter()
    for t in range(9,64,2):
        for perfect in divisors(t):
            weights=perfect[1:]
            if len(weights)<2:
                continue
            for n in range(len(weights),13):
                N=(1<<n)+t
                distinct=set()
                for lengths in partition(n,len(weights)):
                    A=[]
                    for w,size in zip(weights,lengths):
                        for _ in range(size):
                            A.append(w*(1<<len(A)))
                    assert subset_sums(A,N)
                    V={quotient(x,N) for x in A}
                    assert len(V)==n and paths(V,N)==sorted(lengths)
                    stats['exact_divisor_chain_compositions']+=1
                    if list(lengths)!=sorted(set(lengths)):
                        continue
                    if n<=8 and t in (9,27,45):
                        phi=0
                        images=set()
                        for u in range(1,N):
                            if gcd(u,N)==1:
                                phi+=1
                                scaled=[(x*u)%N for x in A]
                                mask=tuple(sorted(quotient(x,N) for x in scaled))
                                if mask not in images:
                                    images.add(mask)
                                    for value in signed_keys(scaled,N):
                                        assert value not in distinct
                                        distinct.add(value)
                                        stats['literal_distinct_residue_sets']+=1
                        assert len(images)*2==phi
                        stats['full_sign_and_unit_orbits']+=1
    for t,n in ((9,4),(15,5),(27,6)):
        N=(1<<n)+t
        p=next(x for x in range(3,t,2) if t%x==0)
        A=[p]+[1<<i for i in range(1,n)]
        for x in range(1,2*N,2):
            first=[2*c for c in A]+[x]
            assert subset_sums(first,2*N)
            assert sorted(c//2 for c in first if c%2==0)==sorted(A)
            for y in range(1,4*N,2):
                second=[2*c for c in first]+[y]
                assert subset_sums(second,4*N)
                assert [c for c in second if c%2]==[y]
                assert sorted(c//2 for c in second if c%2==0)==sorted(first)
                stats['two_step_even_lifts']+=1
    print(json.dumps(dict(sorted(stats.items())),indent=2))


if __name__=='__main__':
    check()
