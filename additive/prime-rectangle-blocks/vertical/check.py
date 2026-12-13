"""Integer tests for vertical digits with additional prime factors."""
from itertools import combinations, product
from math import gcd, isqrt
from pathlib import Path
import json


def prime(n):
    return n > 1 and all(n % d for d in range(2,isqrt(n)+1))


def survey():
    archive = json.loads(Path('/packed/results.json').read_text())['survey']
    pairs = archive['remaining']
    assert len(pairs) == archive['count'] == 13
    assert list(map(tuple, pairs)) == sorted(set(map(tuple, pairs)))
    covered, remaining = [], []
    for u, v in pairs:
        hits = []
        for P,Q in ((u,v), (v,u)):
            p = next(d for d in range(2,P+1) if P%d == 0)
            a = b = 0
            while P%p == 0:
                P //= p
                a += 1
            while Q%p == 0:
                Q //= p
                b += 1
            if P != 1 or not b or (b//gcd(a,b))%2:
                continue
            for q in range(2,Q+1):
                if prime(q) and Q%q == 0 and Q < min(p,q)**2:
                    assert Q%(q*q) and gcd(p,Q) == 1
                    hits.append([p,a,b,Q,q])
        if hits:
            covered.append(dict(pair=[u,v], p_a_b_B_q=hits))
        else:
            remaining.append([u,v])
    # Independent enumeration. Use only the largest prime divisor
    # and compare the actual fourth power of the digit count.
    direct = set()
    for p in range(2,12):
        if not prime(p):
            continue
        for a,b in product(range(1,9), (2,4,6,8)):
            if p**a > 256 or (b//gcd(a,b))%2:
                continue
            for B in range(2,256//(p**b)+1):
                if B%p == 0:
                    continue
                q = max(d for d in range(2,B+1) if prime(d) and B%d == 0)
                if (p**(b//2)*min(p,q))**4 > (p**b*B)**2:
                    direct.add(tuple(sorted((p**a,p**b*B))))
    assert sorted(direct.intersection(map(tuple,pairs))) == [tuple(x['pair']) for x in covered]
    assert len(covered) == 2 and len(remaining) == 11
    return dict(covered=covered, remaining=remaining, count=len(remaining))


def example(e):
    D = 150**2
    digits = sorted(u*5**e + j*125 for u,j in product(range(5),range(3)))
    assert 0 <= digits[0] and digits[-1] < D and len(set(digits)) == 15
    assert len(digits)**4 > D
    words = [a+D*(b+D*c) for a,b,c in product(digits,repeat=3)]
    assert len(set(words)) == 3375 and max(words) < D**3
    levels, extra, odd = [0]*3, [0]*3, [0]*3
    for a,b in combinations(words,2):
        d = abs(a-b)
        t, k = d, 0
        while t%D == 0:
            t //= D
            k += 1
        levels[k] += 1
        # The exact power of two may exceed the cost at this level.
        assert (d & -d) == (t & -t) << (2*k)
        odd[k] += t&1
        x = 0
        while t%5 == 0:
            x += 1
            t //= 5
        if x != e:
            assert x == 3 and t%3 != 0
            extra[k] += 1
    assert levels == [15**k*105*15**(4-2*k) for k in range(3)]
    assert extra == [15**k*15*15**(4-2*k) for k in range(3)]
    assert all(0 < u < v for u,v in zip(odd, levels))
    return dict(e=e, digits=digits, words=len(words), pairs=sum(levels), by_level=levels,
                final_position=extra, odd_after_removal=odd)


def outside():
    # The factor 2 occurs in Q and not in P. Count inverse monomials
    # by their three factor multiplicities. Order does not affect cost.
    seen = eligible = underpaid = 0
    for a in (1,3):
        P, Q = 5**a, 150
        top = P*Q
        for i,j,l in product(range(9), repeat=3):
            if i+j+l > 8:
                continue
            denominator = top * top**i * (top//P)**j * (top//Q)**l
            two = (denominator & -denominator).bit_length()-1
            five = 0
            while denominator%5 == 0:
                five += 1
                denominator //= 5
            assert two == 1+i+j and five == a+2+(a+2)*i+2*j+a*l
            for x,L,k,v in product(range(5), range(1,6), range(4), range(4)):
                C = 1+(x+3+L)//2
                seen += 1
                if five > x+v+4*k+L:
                    continue
                eligible += 1
                assert two <= C+2*k
                if two > C:
                    underpaid += 1
    assert underpaid > 0
    return dict(cases=seen, permitted_by_five=eligible, exceeding_fixed_C=underpaid)


def controls():
    # A fourth j gives the invalid difference 375 when u agrees.
    z = 3*125
    assert z%125 == 0 and z%625 != 0 and z%3 == 0
    # Omitting the factor 2 from the block base loses exactly two
    # outside powers per common block. Equality of sizes is insufficient.
    assert 150**2 == 4*75**2 and 75**2 % 2
    assert 15**4 == (25*9)**2
    return dict(forbidden_difference=z, omitted_factor_base=75**2, equality_B=9)


if __name__ == '__main__':
    print(json.dumps(dict(survey=survey(), examples=[example(e) for e in range(3)],
                          outside=outside(), controls=controls()), indent=2))
