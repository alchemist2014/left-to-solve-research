"""Verify the relative cyclotomic product in Z[z,Y]/Phi_m(z) exactly."""
import json
from functools import cache
from math import gcd


def quotient(dividend, divisor):
    """Monic Euclidean division, using coefficients in ascending order."""
    rest = list(dividend)
    output = [0] * max(0, len(rest) - len(divisor) + 1)
    while len(rest) >= len(divisor):
        offset = len(rest) - len(divisor)
        coeff = rest.pop()
        output[offset] = coeff
        for j, x in enumerate(divisor[:-1]):
            rest[offset + j] -= coeff * x
    return output, rest


@cache
def cyclotomic(m):
    poly = [-1] + [0] * (m - 1) + [1]
    for j in range(1, m):
        if m % j == 0:
            poly, remainder = quotient(poly, cyclotomic(j))
            assert not any(remainder)
    return poly


def primes(m):
    return [q for q in range(2, m + 1)
            if m % q == 0 and all(q % j for j in range(2, q))]


def product(factors, m):
    coeffs = {(0, 0): 1}
    for power, degree in factors:
        new = coeffs.copy()
        for (z, y), value in coeffs.items():
            k = ((z + power) % m, y + degree)
            new[k] = new.get(k, 0) - value
        coeffs = {key: v for key, v in new.items() if v}
    return coeffs


def check(m, g, b):
    left = [(j, 1) for j in range(m) if gcd(j, m) == 1 and j % g == b]
    right = []
    qs = [(1, 1)]
    for p in primes(m):
        if g % p:
            qs.extend([(q * p, -sign) for q, sign in qs])
    for q, sign in qs:
        power = ((b * pow(q, -1, g)) % g) * (m // g)
        (right if sign > 0 else left).append((power, m // (g * q)))
    lhs = product(left, m)
    rhs = product(right, m)
    for key, v in rhs.items():
        lhs[key] = lhs.get(key, 0) - v
    rows = {}
    for (z, y), value in lhs.items():
        if value:
            rows.setdefault(y, [0] * m)[z] += value
    for row in rows.values():
        _, remainder = quotient(row, cyclotomic(m))
        assert not any(remainder), (m, g, b)
    return len(rows)


def main():
    cases = {(m, gcd(m, e), b) for m in range(1, 61)
             for e in range(1, 62, 2) for b in range(gcd(m, e))
             if gcd(b, gcd(m, e)) == 1}
    total_rows = sum(check(*case) for case in sorted(cases))
    print(json.dumps(dict(max_conductor=60, max_odd_component_order=61,
                          distinct_orbit_products=len(cases),
                          nonzero_rows_checked_before_reduction=total_rows), indent=2))


if __name__ == "__main__":
    main()
