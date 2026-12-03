"""Exhaustive tests of the Bose line formula and of the integer carry count."""
from collections import Counter
from itertools import product
from math import gcd
import json
from singer_fields import Field


def bose_field(q):
    field = Field(q)
    add, mul = field.add, field.mul
    for a, b in product(range(1, q), range(q)):
        x = (1, 0)
        elements = []
        logs = {}
        while x not in logs:
            logs[x] = len(elements)
            elements.append(x)
            c, d = x
            x = (mul[a][d], add[c][mul[b][d]])
        if len(elements) == q*q-1 and x == (1, 0):
            return add, elements, logs
    raise AssertionError("no generator")


def test_field(q):
    add, powers, logs = bose_field(q)
    v = q*q-1
    negatives = [row.index(0) for row in add]
    zero, one = (0, 0), (1, 0)
    def plus(x, y):
        return add[x[0]][y[0]], add[x[1]][y[1]]
    def minus(x, y):
        return plus(x, (negatives[y[0]], negatives[y[1]]))
    def trace(i):
        return plus(powers[i], powers[(q*i) % v])
    def norm(x):
        return zero if x == zero else powers[(q+1)*logs[x] % v]
    line = [i for i in range(v) if trace(i) == one]
    assert len(line) == q
    endpoint = {(t-s) % v:s for s in line for t in line if s != t}
    assert len(endpoint) == q*(q-1)
    assert set(endpoint) == {d for d in range(v) if d % (q+1)}
    # h ranges over the line C L at each relative shift C.
    count_rows = count_generic = count_poles = count_pairs = 0
    for offset in range(v):
        exceptional = 0
        for i in line:
            h = (offset+i) % v
            bad = norm(minus(powers[h], one)) == one
            exceptional += bad
            count_rows += 1
            if not bad and h != 0:
                count_generic += 1
                first = minus(one, powers[-q*h % v])
                second = powers[-h % v]
                assert first != second and first not in (zero, one)
                assert second == minus(one, powers[q*logs[first] % v])
            for j in line:
                d = (h+j) % v
                denom = minus(powers[d], powers[q*d % v])
                if denom == zero:
                    assert d not in endpoint
                    count_poles += 1
                    continue
                numer = minus(one, powers[q*d % v])
                k = (logs[numer]-logs[denom]) % v
                assert endpoint[d] == k
                count_pairs += 1
        assert exceptional <= 2
    return (v, line, endpoint), dict(q=q, shift_rows=count_rows, generic_rows=count_generic,
                                      absent_differences=count_poles, endpoint_tests=count_pairs)


def check_lifts(q, v, line, endpoint):
    lifts = integer_offsets = assignments = 0
    rep = lambda i: (i-1) % v+1
    if q <= 5:
        units = [a for a in range(1,v) if gcd(a,v)==1]
        cuts = range(v)
    else:
        units = sorted({1, v-1, next(a for a in range(2,v) if gcd(a,v)==1)})
        cuts = sorted({0, 1, v//3, v//2, v-1})
    for a,b in product(units,cuts):
        real = {i:rep(a*i+b) for i in line}
        direct = Counter(x+y+z-w for x,y,z,w in product(real.values(), repeat=4))
        # Convert each ordered integer pair sum into a signed-difference query.
        pair_sums = Counter(x+y for x,y in product(real.values(),repeat=2))
        diffs = {0:q}
        for d,k in endpoint.items():
            delta = rep(a*(k+d)+b)-real[k]
            assert delta not in diffs
            diffs[delta] = 1
        profile = Counter()
        for s,pairs in pair_sums.items():
            for delta,count in diffs.items():
                profile[s-delta] += pairs*count
        assert direct == profile
        # Explicitly include unsupported integer offsets in the stated hull.
        for t in range(3-v,3*v):
            assert direct[t] == profile[t]
        assignments += q**4
        integer_offsets += 4*v-3
        lifts += 1
    return dict(lifts=lifts, integer_offsets=integer_offsets, direct_quadruples=assignments)


def main():
    data=[]
    for q in (2,3,4,5,7,8,9,11,13,16,25,27,32):
        args,row=test_field(q)
        if q<=16:
            row.update(check_lifts(q,*args))
        data.append(row)
    print(json.dumps(data,indent=2))


if __name__ == '__main__':
    main()
