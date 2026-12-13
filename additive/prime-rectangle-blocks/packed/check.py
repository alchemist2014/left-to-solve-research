"""Integer tests of the two-prime packing argument, Python 3.9+."""
from collections import Counter
from itertools import combinations, product
from math import isqrt
from pathlib import Path
import json


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))


def survey():
    old = json.loads(Path('/edge/results.json').read_text())['survey']
    pairs = old['remaining']
    assert len(pairs) == old['count'] == 18
    assert list(map(tuple, pairs)) == sorted(set(map(tuple, pairs)))
    hits, rest = [], []
    for A, B in pairs:
        candidates = []
        for P, Q in [(A, B), (B, A)]:
            p = next(d for d in range(2, P+1) if P % d == 0)
            a = b = h = 0
            while P % p == 0:
                P //= p
                a += 1
            while Q % p == 0:
                Q //= p
                b += 1
            if P > 1 or Q == 1 or b == 0:
                continue
            q = next(d for d in range(2, Q+1) if Q % d == 0)
            while Q % q == 0:
                Q //= q
                h += 1
            if Q == 1 and q < p and q**h < p**b < q**(h+2):
                candidates.append([p, a, b, q, h])
        if candidates:
            assert len(candidates) == 1
            hits.append(dict(pair=[A,B], p_a_b_q_h=candidates[0]))
        else:
            rest.append([A,B])
    # Independent parameter enumeration with the exact digit count.
    direct = set()
    for p in range(3, 129):
        if not prime(p):
            continue
        for q in range(2, p):
            if p*q > 256 or not prime(q):
                continue
            for a, b, h in product(range(1, 9), repeat=3):
                A, B = p**a, p**b*q**h
                if max(A,B) <= 256 and min(p**b, q**(h+1))**2 > B:
                    direct.add(tuple(sorted((A,B))))
    assert sorted(direct.intersection(map(tuple, pairs))) == [tuple(x['pair']) for x in hits]
    assert len(hits) == 5 and len(rest) == 13
    return dict(covered=hits, remaining=rest, count=len(rest))


def encode(i, base, positions):
    x = 0
    for e in positions:
        i, v = divmod(i, base)
        x += v * base**e
    assert i == 0
    return x


def digits(p, q, E, F):
    b, h = len(E), len(F)
    m, n = p**(2*b), q**(2*h)
    assert E[0] == 0 and max(E) < 2*b and max(F) < 2*h-1
    r = min(p,q)
    size = min(p**b, r*q**h)
    inverse = pow(n, -1, m)
    out = []
    for i in range(size):
        label, last = divmod(i, r)
        x = encode(i, p, E)
        y = encode(label, q, F) + last*q**(2*h-1)
        t = y + n*((x-y)*inverse % m)
        assert 0 <= t < m*n and t%m == x and t%n == y
        out.append(t)
    assert len(set(out)) == size and size**4 > m*n
    return out


def valuation(n, p):
    assert n > 0
    i = 0
    while n % p == 0:
        n //= p
        i += 1
    return i


def check_pairs(p, q, E, F, code, blocks=1):
    b, h = len(E), len(F)
    D = p**(2*b)*q**(2*h)
    words = [0]
    for _ in range(blocks):
        words = [D*x+t for x in words for t in code]
    assert len(set(words)) == len(code)**blocks and 0 <= min(words) <= max(words) < D**blocks
    # Only use the integer difference, ignoring all construction labels.
    counts = Counter()
    for x, y in combinations(words, 2):
        d = abs(x-y)
        level = 0
        while d % D == 0:
            d //= D
            level += 1
        assert level < blocks
        a, c = valuation(d,p), valuation(d,q)
        assert a in E and (c in F or (a == 0 and c == 2*h-1))
        counts['pairs'] += 1
        counts['last_row'] += int(c == 2*h-1)
        counts['later_block'] += int(level > 0)
    return counts


def example(p, blocks):
    E, F = (0,2), (0,1,2)
    code = digits(p, 2, E, F)
    return dict(p=p, q=2, modulus=p**4*64, p_positions=E, q_positions=F,
                digits=code, size=len(code), blocks=blocks, words=len(code)**blocks,
                **check_pairs(p, 2, E, F, code, blocks))


def row_sets(h):
    # Exactly one of i and i+h is selected, and h-1 is selected.
    return {tuple(sorted(i + h*v for i,v in enumerate(bits)))
            for bits in product(range(2), repeat=h) if bits[-1] == 0}


def column_sets(b):
    # Every anti-period modulo b and every cyclic mask starting active.
    return {tuple(i for i in range(2*b) if bits[i % b])
            for bits in product(range(2), repeat=b) if bits[0]
            and any(all(bits[i] + bits[(i+a) % b] == 1
                        for i in range(b)) for a in range(b))}


def placements():
    # Here b=2, h=3. The synthetic arrays are stored only on active
    # columns x=phase+2c, so a step of one column in memory adds two to x.
    counts = Counter()
    patterns = Counter()
    for bits in product(range(2), repeat=14):
        phase = bits[0]
        rows = [list(bits[1+2*y:3+2*y]) + [bits[7+y]]*22 for y in range(3)]
        for y in range(3, 39):
            edge = bits[10+y-3] if y < 6 else bits[13]
            rows.append([edge] + [1-z for z in rows[y-3][:-1]])
        # At most 12 shifts have occurred, so indices c >= 14 have
        # reached the eventual value for each of these rows.
        selected = set()
        last = {}
        for y in range(9, 39):
            assert all(z == rows[y][-1] for z in rows[y][14:])
            if rows[y][-1]:
                selected.add(y)
                last[y] = phase + 2*max(i for i,z in enumerate(rows[y]) if z == 0)
        for y in range(9, 33):
            assert (y in selected) != (y+3 in selected)
            if y in selected:
                assert last[y+6] == last[y]+4
        score = {y: 3*last[y]-2*y for y in range(12, 18) if y in selected}
        assert len(score) == 3
        counts['arrays'] += 1
        for Y, v in score.items():
            if v != max(score.values()):
                continue
            F = tuple(i for i in range(6) if Y-2+i in selected)
            assert F in row_sets(3)
            counts['maximizers'] += 1
            patterns[F] += 1
            w = last[Y] + 2
            for k in range(4):
                base = Y-2+6*k
                x = w+4*k
                i = (x-phase)//2
                assert last[Y+6*k]+2 == x
                for t in F:
                    assert last[base+t] < x
                    assert rows[base+t][i] and rows[base+t][i+1]
                assert rows[base+5][i] and not rows[Y+6*k][i-1]
                counts['windows'] += 1
    assert set(patterns) == row_sets(3)
    return dict(**counts, q_positions=[dict(rows=F, hits=patterns[F]) for F in sorted(patterns)])


def families():
    totals = Counter()
    record = []
    for p,q,b,h in product((2,3,5,7), (2,3,5,7), (2,4,6), range(1,6)):
        if p == q:
            continue
        num = min(p**b, min(p,q)*q**h)
        passes = q**h < p**b < min(p,q)**2*q**h
        assert passes == (num**2 > p**b*q**h)
        if not passes or num > 256:
            continue
        counts = Counter()
        for E, F in product(sorted(column_sets(b)), sorted(row_sets(h))):
            assert len(E) == b and len(F) == h
            code = digits(p, q, E, F)
            seen = check_pairs(p, q, E, F, code)
            assert seen['pairs'] == num*(num-1)//2
            r = min(p,q)
            full, tail = divmod(num, r)
            assert seen['last_row'] == full*r*(r-1)//2 + tail*(tail-1)//2
            counts.update(seen)
            counts['codes'] += 1
        totals.update(counts)
        record.append(dict(p=p,q=q,b=b,h=h,digits=num,**counts))
    return dict(parameters=len(record), totals=totals, cases=record)


def controls():
    out = []
    for p in (3,5):
        # Under a group of p labels the final base-2 digit wraps.
        # The residues for i=0 and i=2 then have the same q part.
        D = p**4*64
        diff = 64*((2*pow(64, -1, p**4)) % p**4)
        assert 0 < diff < D and diff % p**4 == 2 and valuation(diff,2) >= 6
        # Moving the extra location to the next active position would
        # exclude the actual pair i=0,1, which uses the first position.
        code = digits(p, 2, (0,2), (0,1,2))
        t = abs(code[0]-code[1])
        assert valuation(t,p) == 0 and valuation(t,2) == 5
        out.append(dict(p=p, wrapped_difference=diff, wrapped_v2=valuation(diff,2),
                        first_column_required=t))
    # Exceeding either size limit destroys the strict fourth-power bound.
    for p,q,h in ((3,2,4),(7,2,3)):
        N = min(p**2, min(p,q)*q**h)
        assert N**4 < p**4*q**(2*h)
    return dict(position_controls=out, small_base_failure=[3,2,2,4],
                large_base_failure=[7,2,2,3])


if __name__ == '__main__':
    print(json.dumps(dict(survey=survey(), placements=placements(), families=families(),
                          examples=[example(3,3),example(5,2)], controls=controls()), indent=2))
