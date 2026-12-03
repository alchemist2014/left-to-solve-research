"""Finite referee tests of the token identities and the exterior-algebra simplification."""
from collections import Counter
from itertools import combinations
from random import Random
import json

def masks(n, k):
    return [sum(1<<i for i in t) for t in combinations(range(n), k)]

def takebits(m):
    while m:
        bit = m & -m
        yield bit
        m -= bit

def wedge(a, b):
    result = set()
    for i in a:
        for j in b:
            if not i & j:
                result.symmetric_difference_update([i|j])
    return result

def divided(a):
    result = set()
    for i,j in combinations(a,2):
        if not i & j: result.symmetric_difference_update([i|j])
    return result

def coefficients(marks, n):
    triple = {a for a in marks if a.bit_count()==3}
    edge = {a for a in marks if a.bit_count()==2}
    five = wedge(triple, edge)
    for p in range(1,n):
        prev = 1<<(p-1)
        contraction = {a^prev for a in triple if a & prev}
        five ^= wedge({1<<p},divided(contraction))
    return five,divided(triple)

def direct_counts(marks,targets):
    return {target:sum(a<=target-a and target-a in marks for a in marks)
            for target in targets}

def parity_check():
    rng=Random(7451); totals=Counter()
    for n in (6,7,8):
        candidates=[m for m in range(1<<n) if m.bit_count()<=3]
        f,s=masks(n,5),masks(n,6)
        for _ in range(400):
            marks={m for m in candidates if rng.randrange(2)}
            five,six=coefficients(marks,n)
            counts=direct_counts(marks, f+s)
            for t in f: assert (counts[t]%2 == (t in five))
            for t in s: assert (counts[t]%2 == (t in six))
            totals['five_bit_numerical_counts']+=len(f)
            totals['six_bit_numerical_counts']+=len(s)
    return dict(totals)

def factor_check():
    rng=Random(96324);totals=Counter()
    for n in (6,7,8):
        edges=masks(n,2);ones=masks(n,1)
        for _ in range(500):
            linear={v for v in ones if rng.randrange(2)}
            g={v for v in edges if rng.randrange(2)}
            e={v for v in edges if rng.randrange(2)}
            t=wedge(linear,g)
            five,six=coefficients(e|t,n)
            assert not six
            alpha={x<<1 for x in linear if x<<1 < (1<<n)}
            extra=set(e)
            for previous in linear:
                if previous<<1 < (1<<n):
                    contraction={a^previous for a in g if a&previous}
                    extra ^= wedge({previous<<1},contraction)
            formula=wedge(alpha,divided(g)) ^ wedge(t,extra)
            assert formula==five
            totals['factorized_inputs']+=1
            totals['five_form_coefficients']+=len(masks(n,5))
    return dict(totals)

def symplectic_checks():
    n=6; edges=masks(n,2);g={3,12,48}
    annihilators=[];solvers=0
    for m in range(1<<len(edges)):
        f={x for i,x in enumerate(edges) if m >> i & 1}
        prod=wedge(f,g)
        if not prod:annihilators.append(sorted(f))
        if prod==divided(g):solvers+=1
    assert len(annihilators)==2 and sorted(g) in annihilators and solvers==0
    return {'six_space_two_forms':1<<len(edges),'wedge_annihilators':len(annihilators),
            'wedge_equal_divided_square_solutions':solvers}

if __name__=='__main__':
    print(json.dumps({'integer_counts':parity_check(),'factor_substitution':factor_check(),
                      'rank_six':symplectic_checks()},sort_keys=True,indent=2))
