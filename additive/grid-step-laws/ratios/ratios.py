"""Integer Laurent polynomial checks for the two-block proof. Python 3.9+."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from json import dumps
from math import comb, gcd


def divmod_monic(f, g):
    """Low degree first. Quotient and remainder over the integers."""
    assert g[-1] == 1
    r = list(f)
    q = [0] * max(0, len(f)-len(g)+1)
    for i in reversed(range(len(q))):
        q[i] = r[i+len(g)-1]
        for j, c in enumerate(g):
            r[i+j] -= q[i] * c
    while r and r[-1] == 0:
        r.pop()
    return q, r


@lru_cache(None)
def phi(n):
    f = [-1] + [0]*(n-1) + [1]
    for d in range(1, n):
        if n % d == 0:
            f, r = divmod_monic(f, phi(d))
            assert not r
    return f


def check_phase(p, q):
    """Test X^p and X^q and |R(X)|^2=1 at every primitive root of order n."""
    n = abs(p) + abs(q)

    def zero(*terms):
        f = [0]*n
        for power, coefficient in terms:
            f[power % n] += coefficient
        return not divmod_monic(f, phi(n))[1]

    assert not zero((p, 1), (0, -1)) and not zero((q, 1), (0, -1))
    assert zero((p, 1), (-p, 1), (q, -1), (-q, -1))
    # Initial phase Y = X^p for reciprocal powers, Y = -1 for equal powers.
    y, s = (p, 1) if p*q > 0 else (0, -1)
    assert zero((p, 1), (0, -1), (y+q, s), (y, -s))


def binomial(d, n, sign):
    # (sign*(1-W^d))^n, allowing negative d.
    return [(d*i, sign**n*(-1)**i*comb(n, i)) for i in range(n+1)]


def product(f, g):
    result = Counter()
    for i, a in f:
        for j, b in g:
            result[i+j] += a*b
    return result


def check_scaled(p, q, m, l):
    """Compare R(W^m)^l and R(W^l)^m after clearing denominators."""
    # For R(W^u) use numerator 1-W^(up) and denominator W^(uq)-1.
    def power(u, v):
        a = binomial(u*p, abs(v), 1)
        b = binomial(u*q, abs(v), -1)
        return (a, b) if v > 0 else (b, a)

    a, b = power(m, l)
    c, d = power(l, m)
    f = product(a, d)
    f.subtract(product(b, c))
    f = {i: z for i, z in f.items() if z}
    assert f
    # Translate by a monomial. Compute Taylor coefficients in W-1 exactly.
    offset = min(f)
    order = l + abs(m)
    for j in range(order+1):
        value = sum(z*comb(i-offset, j) for i, z in f.items())
        if j < order:
            assert value == 0
    den = (m*q)**l * ((l*q)**m if m > 0 else (-l*p)**(-m))
    r = Fraction(-p, q)
    assert value != 0 and Fraction(value, den) == r**l - r**m
    # At a scaled pole both m*p and m*q powers must be 1 for a common zero.
    # Enumerate possible root orders, retaining only nonzero finite R(W^l).
    exceptional = []
    for n in range(1, abs(m*q)+1):
        if (m*q) % n == 0:
            assert ((m*p) % n == 0) == (m % n == 0)
            if m % n == 0 and (l*q) % n and (l*p) % n:
                exceptional.append(n)
    return max(f) - offset - order, tuple(exceptional)


def main():
    pairs = [(p, q) for p in range(-12, 13) for q in range(-12, 13)
             if p and q and p+q > 0 and gcd(p,q) == 1]
    ratios = [(m, l) for m in range(-8, 9) for l in range(1, 9)
              if m and gcd(m,l) == 1 and (m-l) % 2]
    for p, q in pairs:
        check_phase(p, q)
    assert (1, 1) in pairs
    summary = Counter()
    rows = []
    for m, l in ratios:
        degrees, poles = [], Counter()
        for p, q in pairs:
            degree, orders = check_scaled(p, q, m, l)
            assert degree >= 0
            if p == q:
                assert degree == 2*abs(m)*l - l - abs(m)
            degrees.append(degree)
            poles.update(orders)
            summary.update(tests=1, equal_pair=int(p==q), opposite_signs=int(p*q<0),
                           negative_ratio=int(m<0), tests_with_exceptional_order=int(bool(orders)))
        rows.append([m, l, min(degrees), max(degrees), sorted(poles.items())])
    print('{')
    print('  "pairs": %d, "ratios": %d,' % (len(pairs), len(ratios)))
    print('  "counts": '+dumps(summary)+',')
    print('  "columns": ["m","l","min residual degree","max residual degree",'
          '"[exceptional order, pair count] pairs"],')
    print('  "rows": [')
    print(',\n'.join('    '+dumps(row, separators=(',', ':')) for row in rows))
    print('  ]')
    print('}')


if __name__ == "__main__":
    main()
