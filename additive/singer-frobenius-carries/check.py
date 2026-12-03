"""Exact finite checks of the carry model for normalized Singer differences."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd
import json

from singer_fields import Field


def carry_words(p, length):
    # Each cell of the base-p prefix grid has two equally large triangles.
    grid = p ** (length - 1)
    counts = Counter()
    modulus = 3 * grid
    for a, b in product(range(grid), repeat=2):
        for tail in (1, 2):
            x, y = 3*a + tail, 3*b + tail
            word = []
            for _ in range(length):
                word.append(int(x + y < modulus))
                x, y = p*x % modulus, p*y % modulus
            counts[tuple(word)] += 1
    for word in product((0, 1), repeat=length):
        same = sum(a == b for a, b in zip(word, word[1:]))
        law = Fraction(1, 2) * Fraction(p+1, 2*p)**same * Fraction(p-1, 2*p)**(length-1-same)
        assert Fraction(counts[word], 2*grid*grid) == law
    return 2*grid*grid


def translated_correlation(p, denominator, offset):
    # Split the unit square at every discontinuity of either flag's axis
    # coordinate. Both diagonals have slope -1 with grid-integral intercepts.
    grid = p * denominator
    shift = (1-p)*offset*p
    good = 0
    for a, b in product(range(grid), repeat=2):
        for tail in (1, 2):
            x, y = 3*a + tail, 3*b + tail
            n = 3*grid
            good += x+y < n and (p*x % n) + ((p*y + 3*shift) % n) < n
    tau = Fraction(((1-p)*offset) % denominator, denominator)
    assert Fraction(good, 2*grid*grid) == Fraction(1,4) + (tau-Fraction(1,2))**2/p
    return 2*grid*grid


def finite(q, p):
    v = q*q + q + 1
    marks = set(Field(q).singer())
    # The projective line produced by Field.singer() is a trace-zero translate.
    for shift in range(v):
        normalized = {(s + shift) % v for s in marks}
        if {p*s % v for s in normalized} == normalized:
            break
    else:
        raise AssertionError("no normalized line")
    degree = 0
    power = 1
    while power < q:
        power *= p
        degree += 1
    assert power == q
    period = 3*degree
    assert pow(p,period,v)==1
    assert all(pow(p,j,v)!=1 for j in range(1,period))
    pairs = affines = lags = 0
    example = None
    for a in [i for i in range(1, min(v, 15)) if gcd(i,v)==1]:
        for b in sorted({0, 1, v//3, v//2}):
            X = sorted((a*s+b-1)%v+1 for s in normalized)
            den = {(x-y)%v:y for x in X for y in X if x!=y}
            positive = {x-y for x in X for y in X if x>y}
            assert len(den)==v-1
            both = 0
            for d,y in den.items():
                target = p*d % v
                y_next = (p*y+(1-p)*b-1)%v+1
                assert den[target]==y_next
                assert (y_next+target <= v) == (target in positive)
                both += d in positive and target in positive
            if (a,b)==(1,0):
                example = dict(observed_both=both, starts=v-1, limiting_probability=str(Fraction(p+1,4*p)))
            for j in range(period):
                current = pow(p,j,v)
                reverse = pow(p,-j,v)
                assert sum(current*d%v in positive for d in positive) == sum(
                    reverse*d%v in positive for d in positive)
                lags += 1
            pairs += v-1
            affines += 1
    return dict(q=q, p=p, affines=affines, exact_multiplier_checks=pairs, all_lag_comparisons=lags, seed=example)


if __name__ == "__main__":
    examples = [(2,2),(3,3),(4,2),(5,5),(7,7),(8,2),(9,3),(16,2),(25,5),(27,3),(32,2)]
    data = dict(carry_triangles=sum(carry_words(p,m) for p in [2,3,5] for m in range(1,5)),
                translated_triangles=sum(translated_correlation(p,k,b) for p in [2,3,5] for k in range(1,8) for b in range(k)),
                fields=[finite(q,p) for q,p in examples])
    print(json.dumps(data,indent=2))
