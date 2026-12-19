#!/usr/bin/env python3
"""Finite algebra checks for the recurring-residue argument.

Run with nice -n 19 python3 residues/check.py. No third-party modules.
All generating subsets containing 0 of C_q, 2 <= q <= 11, are enumerated.
Translation puts any generating-differences set into this family.
The tests concern lattice steps, Freiman rectification, and finite F_2
group algebras only. They do not test any statement about infinite sets,
valuations, transcendence, or the existence of a counterexample.
"""
import itertools as it
from collections import Counter
from functools import lru_cache
from math import gcd

if not __debug__:
    raise RuntimeError("This audit requires assertions. Run without -O.")

STATS = Counter()


def add(u, v, scale=1):
    return tuple(x + scale * y for x, y in zip(u, v, strict=True))


def dot(u, v):
    return sum(x * y for x, y in zip(u, v, strict=True))


def mul(v, matrix):
    return tuple(dot(v, col) for col in zip(*matrix))


def basis(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def count_row(indices, n):
    return tuple(indices.count(i) for i in range(1, n + 1))


def primitive(v):
    d = gcd(*v)
    return tuple(x // d for x in v) if d else v


def reduce_row(v, pivots):
    for i, b in sorted(pivots.items()):
        if v[i]:
            v = primitive(tuple(x * b[i] - v[i] * y for x, y in zip(v, b)))
    return v


@lru_cache(None)
def rectifies(d, Y, s):
    """Independent rational elimination of genuine s-term relations.

    Distinct cyclic sums must stay distinct in the rational quotient.
    This is equivalent to an integer Freiman isomorphism by a generic
    linear functional, with padding accounting for injectivity.
    """
    pivots, reps = {}, {}
    for terms in it.combinations_with_replacement(range(len(Y)), s):
        key = sum(Y[i] for i in terms) % d
        x = count_row(terms, len(Y) - 1)
        if key in reps:
            v = reduce_row(add(x, reps[key], -1), pivots)
            if any(v):
                pivots[next(i for i, a in enumerate(v) if a)] = primitive(v)
        else:
            reps[key] = x
    return all(any(reduce_row(add(x, y, -1), pivots))
               for x, y in it.combinations(reps.values(), 2))


def bezout(x, y):
    a, b, c, d = 1, 0, 0, 1
    while y:
        q = x // y
        x, y = y, x - q * y
        a, b, c, d = c, d, a - q * c, b - q * d
    if x < 0:
        x, a, b = -x, -a, -b
    return x, a, b


def extend(C, B, m, v):
    """Update inverse unimodular matrices so the first m+1 rows of B
    span the new saturation. A row x has adapted coordinates x C.
    """
    n = len(C)
    for j in range(m + 1, n):
        if not v[j]:
            continue
        x, y = v[m], v[j]
        g, a, b = bezout(x, y)
        u, w = x // g, y // g
        for row in C:
            r, s = row[m], row[j]
            row[m], row[j] = a * r + b * s, -w * r + u * s
        r, s = B[m], B[j]
        B[m] = tuple(u * i + w * k for i, k in zip(r, s))
        B[j] = tuple(-b * i + a * k for i, k in zip(r, s))
        v[m], v[j] = g, 0
    assert v[m] and not any(v[m + 1:])


def minor_cols(rows):
    pivots = {}
    for row in rows:
        v = reduce_row(row, pivots)
        assert any(v)
        pivots[next(i for i, a in enumerate(v) if a)] = primitive(v)
    return sorted(pivots)


def determinant(rows, cols):
    """Bareiss elimination on an integer minor, absolute determinant."""
    M = [[row[j] for j in cols] for row in rows]
    if not M:
        return 1
    n, den = len(M), 1
    for i in range(n - 1):
        z = next((k for k in range(i, n) if M[k][i]), None)
        if z is None:
            return 0
        M[i], M[z] = M[z], M[i]
        for k in range(i + 1, n):
            for j in range(i + 1, n):
                num = M[k][j] * M[i][i] - M[k][i] * M[i][j]
                assert num % den == 0
                M[k][j] = num // den
        den = M[i][i]
    return abs(M[-1][-1])


def next_row(Y, d, C, B, m, order, halve=False):
    n = len(C)
    seen = {}
    for terms in it.combinations_with_replacement(range(n + 1), order):
        x = count_row(terms, n)
        label = mul(x, C)[m:]
        key = dot(x, Y[1:]) % d
        if halve:
            # h on the free quotient is the integer lift using the last
            # n-m adapted basis images, not the original coordinate sum.
            h = tuple(dot(r, Y[1:]) for r in B[m:])
            key = (tuple(i % 2 for i in label), dot(label, h) % (2 * d))
        if key not in seen:
            seen[key] = (x, label)
            continue
        y, other = seen[key]
        v = add(label, other, -1)
        if not any(v):
            continue
        raw = add(x, y, -1)
        if halve:
            assert all(z % 2 == 0 for z in v)
            g = mul((0,) * m + tuple(z // 2 for z in v), B)
            assert not any(mul(add(add(g, g), raw, -1), C)[m:])
        else:
            g = raw
        assert dot(g, Y[1:]) % d == 0
        return g, raw
    return None


def lattice(q, Y, mode):
    """Ordinary order 2 or 3, or mode 0 for pairs plus half triples."""
    n = len(Y) - 1
    C, B = [list(r) for r in basis(n)], basis(n)
    rows, raw_rows = [], []
    d, index, scale, cost = q, 1, 1, 1
    lift = None
    while d > 1:
        m = len(rows)
        assert m < n
        chosen = next_row(Y, d, C, B, m, mode or 2)
        if chosen is None and d == q and mode == 2:
            lift = ((0,) * (n - m),) + tuple(tuple(r[m:]) for r in C)
            h = tuple(dot(r, Y[1:]) for r in B[m:])
            assert all((dot(a, h) - y) % q == 0 for a, y in zip(lift, Y))
            lift = (lift, h)
        if chosen is None and mode == 0:
            chosen = next_row(Y, d, C, B, m, 3, True)
            if chosen is not None:
                scale *= 2
                cost *= 3
                STATS["half_rows"] += 1
        elif chosen is not None:
            cost *= mode or 2
        if chosen is None:
            break
        g, raw = chosen
        rows.append(g)
        raw_rows.append(raw)
        v = list(mul(g, C))
        factor = gcd(*v[m:])
        assert factor > 0
        extend(C, B, m, v)
        assert abs(v[m]) == factor and mul(g, C) == tuple(v)
        d2 = gcd(q, *(dot(r, Y[1:]) for r in B[:m + 1]))
        assert d % d2 == 0 and factor % (d // d2) == 0
        if d2 == d:
            STATS["steps_without_subgroup_growth"] += 1
        elif d2 > 1:
            STATS["intermediate_proper_quotients"] += 1
        d, index = d2, index * factor
    assert all(mul(r, C) == e for r, e in zip(B, basis(n)))
    cols = minor_cols(rows)
    det = determinant(rows, cols)
    assert det == index * determinant(B[:len(rows)], cols)
    assert index % (q // d) == 0 and det >= index
    assert det * scale == determinant(raw_rows, cols) <= cost
    if d == 1:
        assert q * scale <= cost and q <= (mode or 2) ** n
    return d == 1, lift, scale


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def rotate(mask, shift, n):
    shift %= n
    return ((mask << shift) & ((1 << n) - 1)) | (mask >> (n - shift))


def product(P, Q, n):
    out = 0
    for j in bits(Q):
        out ^= rotate(P, j, n)
    return out


def projection(P, d):
    return (P >> d) ^ (P & ((1 << d) - 1))


def binary_eliminate(v, pivots, witness=0):
    while v:
        i = v.bit_length() - 1
        if i not in pivots:
            break
        w, u = pivots[i]
        v ^= w
        witness ^= u
    return v, witness


def convolution_basis(P, D, n):
    pivots = {}
    for u in D:
        v, z = binary_eliminate(rotate(P, u, n), pivots, 1 << u)
        if v:
            pivots[v.bit_length() - 1] = (v, z)
    return pivots


def poly_div(a, b):
    assert b
    q = 0
    while a and a.bit_length() >= b.bit_length():
        shift = a.bit_length() - b.bit_length()
        a ^= b << shift
        q ^= 1 << shift
    return q, a


def annihilator(P, n):
    modulus = (1 << n) | 1
    a, b = modulus, P
    while b:
        a, b = b, poly_div(a, b)[1]
    h, r = poly_div(modulus, a)
    assert not r
    return h


def finite_parity(d, Y, lift):
    """Run all binary P on the doubled fibers whenever a free lift exists."""
    labels, h = lift
    D = Y + tuple(d + r for r in Y)
    L = {u: labels[Y.index(u % d)] for u in D}
    eps = {u: ((u - dot(L[u], h)) // d) % 2 for u in D}
    colors = {u: (eps[u], u % 2, *(z % 2 for z in L[u])) for u in D}
    masks = tuple(sum(1 << u for u in D if colors[u][i])
                  for i in range(len(colors[0])))
    n = 2 * d
    STATS["liftable_sets"] += 1
    # Independently check that the pairs (L-sum, epsilon-sum) classify
    # doubled sums. Their binary labels therefore preserve equalities.
    forward, backward = {}, {}
    for u, v in it.product(D, repeat=2):
        key = add(L[u], L[v]), eps[u] ^ eps[v]
        total = (u + v) % n
        assert forward.setdefault(total, key) == key
        assert backward.setdefault(key, total) == total

    for subset in range(1, 1 << len(D)):
        P = sum(1 << D[i] for i in bits(subset))
        STATS["nonzero_binary_leading_vectors"] += 1
        P0 = projection(P, d)
        pivots = convolution_basis(P, D, n)
        assert (len(pivots) == len(D)) == bool(P0)
        if not P0:
            STATS["cancelled_projections"] += 1
        eligible = True
        for mask in masks:
            left, right = P & mask, P & ~mask
            cross = product(projection(left, d), projection(right, d), d)
            if cross:
                eligible = False
                break
            # First mask is epsilon. Later masks are tested only if
            # epsilon already singled out one lift per base residue.
            assert not left or not right
        if not eligible:
            continue
        assert P0 and len({colors[u] for u in bits(P)}) == 1
        STATS["homogeneous_leading_vectors"] += 1
        H = annihilator(P, n)
        # Compare two independent ways of solving P t^j = P Q.
        # First use multiplication columns, then reduction modulo H.
        hpiv = {}
        for u in D:
            v, z = binary_eliminate(poly_div(1 << u, H)[1], hpiv, 1 << u)
            assert v
            hpiv[v.bit_length() - 1] = (v, z)
        for j in range(n):
            if j in L:
                continue
            STATS["exceptional_shift_tests"] += 1
            v, Q = binary_eliminate(rotate(P, j, n), pivots)
            v2, Q2 = binary_eliminate(poly_div(1 << j, H)[1], hpiv)
            assert bool(v) == bool(v2)
            if v:
                continue
            assert Q == Q2 and product(P, Q, n) == rotate(P, j, n)
            STATS["solvable_exceptional_shifts"] += 1
            # Verify the beta extraction if a witness is encountered.
            pieces = {}
            for u in bits(Q):
                key = eps[u], tuple(a % 2 for a in L[u])
                pieces[key] = pieces.get(key, 0) | (1 << u)
            covered = 0
            for W in pieces.values():
                outputs = product(P, W, n)
                assert outputs and not covered & outputs
                covered |= outputs
                beta = set()
                for s in bits(outputs):
                    p = (s - j) % n
                    assert (P >> p) & 1
                    values = {add(add(L[u], L[v]), L[p], -1)
                              for u in bits(P) for v in bits(W)
                              if (u + v) % n == s}
                    assert len(values) == 1
                    beta.update(values)
                assert len(beta) > 1
                for u, v in it.combinations(beta, 2):
                    diff = add(u, v, -1)
                    assert not any(a % 2 for a in diff)
                    assert dot(diff, h) % n == 0
            assert covered == rotate(P, j, n)


def controls():
    # This rank-one lift of four classes in C12 has solvable shifts.
    # The small exhaustive family alone never enters the beta branch.
    before = STATS["solvable_exceptional_shifts"]
    finite_parity(12, (0, 5, 8, 9), (((0,), (17,), (8,), (9,)), (1,)))
    STATS["solvable_control_shifts"] = STATS["solvable_exceptional_shifts"] - before
    assert STATS["solvable_control_shifts"] == 16
    # C6: 0,1,2 admits the ordinary lift. In C12, 0 and 8 project to
    # 0 and 2 with opposite epsilon. Omitting that color would allow
    # a spurious witness where the difference 6 has a nonzero half.
    P = (1 << 0) | (1 << 8)
    assert product(P, P, 12) == rotate(P, 4, 12)
    assert product(1, 1 << 2, 6) != 0
    assert (6 % 6 == 0) and ((6 // 2) % 6 != 0)
    # C3 doubles to C6. This witness has leading numerical parity
    # opposite the exception, but fails the epsilon projection test.
    assert product(1 | (1 << 4), (1 << 1) | (1 << 3), 6) == rotate(17, 5, 6)
    assert product(1, 1 << 1, 3) != 0
    # Nonvacuous half rows. The ordinary pair relations lift to Z.
    # The genuine triple differences are 96-14=82, 192-28=164.
    for q, Y in ((41, (0, 1, 2, 4, 8, 16, 32)),
                 (82, (0, 1, 2, 4, 8, 16, 32, 64))):
        assert rectifies(q, Y, 2)
        assert not lattice(q, Y, 2)[0]
        finished, _, scale = lattice(q, Y, 0)
        assert finished and scale == 2
        STATS["extra_half_row_controls"] += 1


def main():
    for q in range(2, 12):
        for mask in range(1, 1 << (q - 1)):
            Y = (0,) + tuple(i + 1 for i in bits(mask))
            if gcd(q, *Y) != 1:
                continue
            STATS["generating_subsets_containing_zero"] += 1
            for s in (2, 3):
                quotients = [(d, tuple(sorted({a % d for a in Y})))
                             for d in range(2, q + 1) if q % d == 0]
                ok = [not rectifies(d, Z, s) for d, Z in quotients]
                STATS["quotient_rectification_checks"] += len(ok)
                done, lift, _ = lattice(q, Y, s)
                assert done == all(ok), (q, Y, s)
                if done:
                    STATS[f"ordinary_order_{s}_bound_instances"] += 1
                if s == 2 and lift:
                    assert rectifies(q, Y, 2)
                    finite_parity(q, Y, lift)
            if lattice(q, Y, 0)[0]:
                STATS["pair_or_half_bound_instances"] += 1
    # Report zero counts too, to avoid implying nonvacuous coverage.
    STATS["solvable_exceptional_shifts"] += 0
    STATS["half_rows_in_small_range"] = STATS["half_rows"]
    STATS["solvable_shifts_in_small_range"] = STATS["solvable_exceptional_shifts"]
    controls()
    print("PASS finite algebra only, no test of the infinite theorem")
    for k in sorted(STATS):
        print(k, STATS[k])


if __name__ == "__main__":
    main()
