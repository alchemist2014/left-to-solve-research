"""Exact four-term polynomial tests, Python 3.9 or later."""
from collections import Counter
from itertools import combinations, product
from json import dumps
from math import gcd


def divide(f, g):
    """Return the integer quotient or None. Constant coefficients first."""
    n = len(g)-1
    if len(f) <= n:
        return None
    terms = [(i,c) for i,c in enumerate(g) if c]
    r = list(f)
    out = [0]*(len(r)-n)
    for j in reversed(range(len(out))):
        if r[n+j]:
            v, rem = divmod(r[n+j], g[n])
            if rem:
                return None
            out[j] = v
            for i,c in terms:
                r[i+j] -= c*v
    return None if any(r) else out


def passes(exps, coeffs, d):
    # Gauss's lemma suffices because the content of D divides that of N.
    v = exps[-1]
    D = [0]*(d*v+1)
    N = [0]*((d*d+1)*v+1)
    for e, a in zip(exps, coeffs):
        D[e*d] = a
        for k, b in zip(exps, coeffs):
            N[e*d*d+k] += a*b
    return divide(N, D) is not None


def cyclotomics(max_degree):
    # n / phi(n)^2 <= 2 by the prime factor formula.
    all_phi = {}
    for n in range(1, 2*max_degree**2+1):
        f = [-1] + [0]*(n-1) + [1]
        for d in range(1, n):
            if n % d == 0:
                f = divide(f, all_phi[d])
                assert f is not None
        all_phi[n] = f
    return [p for p in all_phi.values() if len(p) <= max_degree+1]


def torsion(exps, coeffs, phi):
    # A rational polynomial with only roots of unity is integral after
    # monic normalization. No reciprocal-shape assumption is used here.
    c = coeffs[-1]
    if abs(coeffs[0]) != abs(c) or any(a % c for a in coeffs):
        return False
    f = [0]*(exps[-1]+1)
    for i,a in zip(exps, coeffs):
        f[i] = a//c
    for p in phi:
        while (q := divide(f, p)) is not None:
            f = q
    return f == [1]


def main():
    top = 10
    digits = (-3, -2, -1, 1, 2, 3)
    coeffs = [c for c in product(digits, repeat=4) if sum(c)]
    phi = cyclotomics(top)
    rows, survivors = [], []
    overall = Counter()
    for w in range(3, top+1):
        count = Counter()
        for u, v in combinations(range(1,w), 2):
            if gcd(u,v,w) != 1:
                continue
            exps = (0,u,v,w)
            count.update(patterns=1)
            for c in coeffs:
                d2, d3 = (passes(exps, c, d) for d in (2,3))
                tor = torsion(exps, c, phi)
                if tor:
                    assert u+v == w and c == c[::-1]
                    b = c[1]//c[0]
                    assert b == 1 or (v == 2 and b in (2,3))
                if d2 and d3:
                    survivors.append([exps, c])
                expected = w == 3 and len(set(c)) == 1
                assert (d2 and d3) == expected
                count.update(tested=1, d2=int(d2), d3=int(d3), both=int(d2 and d3),
                             torsion=int(tor), nontorsion=int(not tor),
                             nontorsion_d2=int(not tor and d2),
                             nontorsion_d3=int(not tor and d3))
        rows.append(dict(w=w, **count))
        overall.update(count)
    # The two extra primitive cyclotomic shapes at u=1, v=2.
    for b in (2,3):
        c = (1,b,b,1)
        assert torsion((0,1,2,3), c, phi)
        assert not passes((0,1,2,3), c, 2)
    # Outside the coefficient box, one dilation alone can leave non-torsion
    # examples. Here W=(1-2x)(1-2x^d) has the positive root 1/2.
    for d in (2,3):
        exps, c = (0,1,d,d+1), (1,-2,-2,4)
        assert not torsion(exps, c, phi)
        assert passes(exps, c, d) and not passes(exps, c, 5-d)
    print('{')
    print('  "controls": "Both b=2,3 fail dilation 2. Each (1-2x)(1-2x^d) passes only d.",')
    print('  "coefficient_quadruples": %d,' % len(coeffs))
    print('  "totals": '+dumps(overall)+',')
    print('  "survivors_exponents_and_coefficients": '+dumps(survivors)+',')
    print('  "by_degree": [')
    print(',\n'.join('    '+dumps(r) for r in rows))
    print('  ]')
    print('}')


if __name__ == '__main__':
    main()
