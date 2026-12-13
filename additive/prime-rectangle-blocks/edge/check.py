"""Exact finite tests for P=p^a, Q=p^2 q^2 with p>q and a odd."""
import json
from collections import Counter
from itertools import product
from math import isqrt
from pathlib import Path


def prime(v):
    return v >= 2 and all(v % d for d in range(2, isqrt(v)+1))


def survey():
    old = json.loads(Path('/crt/remaining.json').read_text())
    pairs = old['remaining']
    assert len(pairs) == old['count'] == 26
    assert list(map(tuple, pairs)) == sorted(set(map(tuple, pairs)))
    hits, rest = [], []
    for a, b in pairs:
        assert 2 <= a < b <= 256
        matches = []
        for P, Q in [(a, b), (b, a)]:
            p = next(i for i in range(2, P+1) if P % i == 0)
            assert prime(p)
            r, e = P, 0
            while r % p == 0:
                r //= p
                e += 1
            q = isqrt(Q) // p
            if r == 1 and e % 2 and Q == (p*q)**2 and p > q and prime(q):
                matches.append([p, e, q])
        if matches:
            assert len(matches) == 1
            hits.append(dict(pair=[a, b], p_a_q=matches[0]))
        else:
            rest.append([a, b])
    # Independently enumerate all possible parameters in the box.
    direct = []
    for p in range(3, 9):
        for q in range(2, p):
            for e in (1, 3, 5):
                if prime(p) and prime(q) and max(p**e, (p*q)**2) <= 256:
                    direct.append(sorted([p**e, (p*q)**2]))
    assert [v['pair'] for v in hits] == sorted(direct)
    assert len(hits) == 8 and len(rest) == 18
    return dict(covered=hits, remaining=rest, count=len(rest))


def markers(col):
    return sorted(max(y for y in range(r, len(col), 2) if not col[y])+2
                  for r in (0, 1))


def arrays():
    gaps, offsets = Counter(), Counter()
    failed_floor = 0
    for bit in product(range(2), repeat=13):
        # Active columns are x=phase+2c. The first six rows at c=0
        # are free. For c>0 the first two rows stabilize at c=3.
        phase = bit[0]
        cols = [list(bit[1:7]) + [1]*70]
        for c in range(1, 26):
            start = 7 + 2*min(c-1, 2)
            cols.append(list(bit[start:start+2]) + [1-x for x in cols[-1][:-2]])
        def g(x, y):
            return 0 if (x-phase) % 2 else cols[(x-phase)//2][y]
        I = phase + 12
        low, high = markers(cols[6])
        n = (high-low+3)//4
        j = low + 4*n
        gaps[high-low] += 1
        offsets[j-high] += 1
        assert high < j < high+4
        assert low+4*(n-1) < high
        failed_floor += int(low+4*((high-low)//4) <= high)
        assert 6+2*(n+1)+1 < len(cols)
        for k in range(n+2):
            i, y = I+4*k, high+4*k
            assert markers(cols[6+2*k]) == [low+4*k, y]
            assert y+5 < len(cols[0])
            assert all(g(i, t) for t in range(y, len(cols[0])))
            assert not g(i, y-2) and g(i+2, y)
            if 1 <= k <= n:
                assert j+1 <= y and g(i, j)
        assert not g(I+4*n, j-2) and g(I+4*n+2, j)
    assert failed_floor == sum(gaps.values()) == 8192
    return dict(arrays=sum(gaps.values()), gap_counts=dict(sorted(gaps.items())),
                j_offsets=dict(sorted(offsets.items())), floor_failures=failed_floor)


def tables(p, q):
    # Row index for p, column index for q. Test all arrays of masses
    # from {0,1,2} in this small rectangle, with no Fourier arithmetic.
    counts = Counter()
    for a in product(range(3), repeat=p*q):
        counts['tables'] += 1
        u = a[0]
        A, B = sum(a[q::q]), sum(a[1:q])
        C = sum(a)-u-A-B
        deficit = sum(a)-q*u
        mixed = all(a[i*q+j]+u == a[i*q]+a[j]
                    for i in range(1, p) for j in range(1, q))
        if not mixed:
            if deficit < 0:
                counts['growth_fails_without_mixed'] += 1
            continue
        counts['mixed'] += 1
        assert (p-1)*deficit == (p-q)*A+p*C
        if p > q:
            assert deficit >= 0
            if deficit == 0:
                assert A+C == 0
                counts['equal'] += 1
        if deficit < 0:
            counts['growth_fails'] += 1
        if deficit == 0 and A+C:
            counts['equality_without_stall'] += 1
    assert counts['growth_fails_without_mixed']
    if p == q:
        assert counts['equality_without_stall']
    if p < q:
        assert counts['growth_fails']
    return dict(p=p, q=q, **counts)


def certificate(p, q, n, j):
    # u(x,y) are formal variables measured from (I_0,Y_0).
    # Verify a nonnegative certificate for the strict gain by expanding
    # every term at every vertex. Use integer arithmetic throughout.
    assert p > q > 1 and n >= 1 and j in (1, 3)
    F, W, B = (p-1)*(p-q), (p-1)**2, p*q
    u = Counter()
    checks = Counter()

    def term(x, y, coeff, kind):
        assert x >= 0 and y >= 0 and x+(kind != 'V') <= 4*(n+1) and y+1 <= 4*(n+1)
        if kind in ('H', 'V', 'C'):
            assert coeff >= 0
        elif kind == 'free':
            assert x == y and x % 4 == 0
        else:
            assert kind == 'mixed'
            permitted = ((x == y+2 and y % 4 == 0)
                         or (y == j and 4 <= x <= 4*n and x % 4 == 0)
                         or (x == 4*n+2 and y == j))
            assert permitted
        if not coeff:
            return
        checks[kind] += 1
        # In order lower left, lower right, upper left, upper right.
        a, b, c, d = {
            'H': (-1, 1, 0, 0),
            'V': (-1, 0, 1, 0),
            'C': (1, -1, -1, 1),
            'free': (-p, 1, 0, 0),
            'mixed': (-p*q, q, p, -1)
        }[kind]
        u[x, y] += a*coeff
        u[x+1, y] += b*coeff
        u[x, y+1] += c*coeff
        u[x+1, y+1] += d*coeff

    def pay(x, top, coeff, row, debit):
        # coeff H(x,top) - debit H(x,row), expanded with no
        # negative inequality coefficients by supermodularity.
        assert top >= row
        term(x, top, coeff-debit, 'H')
        for y in range(row, top):
            term(x, y, debit, 'C')

    for k in range(n+1):
        I = Y = 4*k
        J = I+2
        f = F*p**(n-k)
        w = W*B**(n-k) + (f*(q-1) if k == 0 else 0)
        assert w % (p-1) == 0
        v = w//(p-1)
        # w e_k pays for the slack. At k=0 include the first row
        # identity. Later include D_{I_{k+1}} - p D_{I_k} at row j,
        # ending instead with -p D_{I_n}. D_x = q u(x,j)-u(x,j+1).
        term(I, Y, q*w, 'free')
        term(J, Y, v, 'mixed')
        for y in range(Y+1, Y+4):
            discount = (q if y == j else q-1)*f if k == 0 and y >= j else 0
            term(I+4, y, w-discount, 'V')
        if k == 0:
            term(I+1, Y, q*w, 'H')
            term(J, Y, v*(p-q), 'H')
            term(J, Y, v*p, 'C')
            term(J+1, Y+1, w, 'H')
            continue
        term(I, j, f, 'mixed')
        term(I+1, j, q*f, 'H')
        pay(I+1, Y, q*w, j+1, f)
        if k < n:
            term(J, j, q*f, 'H')
            pay(J, Y, v*(p-q), j+1, f)
            term(J, Y, v*p, 'C')
            term(J+1, j, q*f, 'H')
            pay(J+1, Y+1, w, j+1, f)
        else:
            assert f % (p-1) == 0
            d = f//(p-1)
            term(J, j, d, 'mixed')
            term(J, j, d, 'C')
            pay(J, Y, v*(p-q), j, d*(q-1))
            term(J, Y, v*p, 'C')
            term(J+1, Y+1, w, 'H')
    edge = 4*(n+1)
    lhs = {k: v for k, v in u.items() if v}
    gain = F*p**n*(q-1)*B
    target = {(edge, edge): W, (0, 0): -W*B**(n+1)-gain}
    assert gain > 0 and lhs == target, (p, q, n, j, lhs, target)
    # A missing terminal equation must leave an uncancelled vertex.
    assert u[4*n+3, j+1]+F//(p-1) != 0
    return checks


def algebra():
    counts = Counter()
    cases = 0
    for p, q, n, j in product([2, 3, 5, 7, 11, 13], [2, 3, 5, 7, 11, 13],
                              range(1, 17), (1, 3)):
        if p > q:
            counts.update(certificate(p, q, n, j))
            cases += 1
    assert cases == 480
    return dict(certificates=cases, nonzero_terms=dict(sorted(counts.items())),
                missing_terminal_failures=cases)


if __name__ == '__main__':
    print(json.dumps(dict(survey=survey(), transitions=arrays(),
                          microscopic=[tables(p, q) for p, q in [(3,2), (2,3), (2,2)]],
                          algebra=algebra()), indent=2))
