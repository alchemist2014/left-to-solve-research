"""Finite identities for the modulo-eight refinement, Python 3.10+.

Enumerate all supports in [0, 15] and check the pair counts, the cleared
rational identities and their odd-exponent projections over F_2. Also check
the transversal classification. These tests do not verify the hypotheses
on an infinite set or the function-field pole argument.
"""
from collections import Counter
from itertools import combinations_with_replacement, product


def require(condition, *context):
    if not condition:
        raise ArithmeticError(context)


def indices(poly):
    """Polynomials are bit masks of their nonzero coefficients."""
    while poly:
        bit = poly & -poly
        yield bit.bit_length() - 1
        poly ^= bit


def mul(*polys):
    result = 1
    for poly in polys:
        value = 0
        for i in indices(poly):
            value ^= result << i
        result = value
    return result


def square(poly):
    return sum(1 << (2*i) for i in indices(poly))


def dot(poly):
    return sum(1 << i for i in indices(poly) if i % 2)


def unordered(poly):
    result = 0
    for i, j in combinations_with_replacement(indices(poly), 2):
        result ^= 1 << (i+j)
    return result


def split(poly):
    parts = [0] * 4
    for i in indices(poly):
        parts[i % 4] |= 1 << (i // 4)
    return parts


def transversals():
    actual = {tuple(i + 4*b for i, b in enumerate(flags))
              for flags in product((0, 1), repeat=4)}
    actual = {frozenset(row) for row in actual}
    expected = {frozenset((offset + unit*i) % 8 for i in range(4))
                for offset in range(8) for unit in (1, 3)}
    require(len(actual) == 16 and actual == expected, "transversals")
    return len(actual)


def check(mask, counts):
    B, U, C, V = split(mask)
    zero, p, two, q = split(unordered(mask))
    R = zero ^ (unordered(C) << 1)
    W = unordered(B)
    F = dot(B)
    require(p == mul(B, U) ^ (mul(C, V) << 1), mask, "class one")
    require(q == mul(B, V) ^ mul(C, U), mask, "class three")
    require(W == R ^ (mul(U, V) << 1), mask, "class zero")
    require(two == unordered(U) ^ (unordered(V) << 1) ^ mul(B, C),
            mask, "class two")
    require(dot(W) == mul(F, B ^ F), mask, "odd pair sums")

    E = square(B) ^ (square(C) << 1)
    P = square(p) ^ (square(q) << 1)
    D = mul(C, P) << 1
    require(P == mul(E, square(U) ^ (square(V) << 1)), mask, "P")
    M = mul(p, q) << 1
    require(mul(square(E), W ^ R) == mul(E, M) ^ mul(D, B),
            mask, "cleared pair equation")
    left = mul(square(E), square(F) ^ mul(B, F)) ^ mul(D, F)
    right = (mul(square(E), dot(R)) ^ mul(E, dot(M))
             ^ (mul(M, square(C)) << 1) ^ mul(dot(D), B))
    require(left == right, mask, "quadratic for odd part")

    for Y, s, t, offset in ((U, p, mul(C, q) << 1, 1), (V, q, mul(C, p), 0)):
        require(mul(E, Y) == mul(s, B) ^ t, mask, "numerator", offset)
        require(mul(s, F) == (mul(E, dot(Y)) ^ mul(dot(s), B) ^ dot(t)
                              ^ mul(square(C) << 1, Y)),
                mask, "derivative", offset)
        # Square the numerator first, then substitute B^2 = x C^2.
        value = mul(square(s), square(C) << 1) ^ square(t)
        require(value == mul(square(C), P) << offset, mask, "root", offset)
        if C and P:
            require(value != 0, mask, "root cancellation", offset)
    counts["supports"] += 1
    if B and U and V:
        if not C:
            counts["C_zero"] += 1
        elif not p:
            counts["p_zero"] += 1
        elif not q:
            counts["q_zero"] += 1
        else:
            counts["all_nonzero"] += 1


if __name__ == "__main__":
    totals = Counter(transversals=transversals())
    for support in range(1 << 16):
        check(support, totals)
    require(totals["supports"] == 65536, totals)
    for key in ("C_zero", "p_zero", "q_zero", "all_nonzero"):
        require(totals[key] > 0, key, totals)
    print("Finite identities passed.")
    for key in sorted(totals):
        print(key, totals[key])
