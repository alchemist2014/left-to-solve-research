"""Signed factor matchings and four-term obstructions. Python 3.9+."""
from collections import Counter
from itertools import combinations, product
from json import dumps
from math import gcd


def match(signs, d):
    # For each input magnitude j, use coefficient k in H(s z).
    slots = []
    for j in (1, 2, 3, 6):
        k = d if j == 1 else 1
        s = (6*j//k)*signs[j]*signs[k]
        assert s*k*signs[k] == 6*j*signs[j]
        slots.append((s,k))
    assert len(set(slots)) == 4
    powers = tuple(s for s,k in slots)
    assert abs(powers[0]) == 6//d
    assert tuple(abs(s)//6 for s in powers[1:]) == (2,3,6)
    assert powers[0]*(d*signs[1]*signs[d]) == 6
    return powers


def offsets(top):
    for u,v,w in combinations(range(1, top+1), 3):
        if gcd(u,v,w) == 1:
            yield (0,u,v,w)


def pairing(E, r, s):
    # If alpha has infinite order, all signed r- and s-preimages must vanish.
    # Each occupied residue class must therefore have at least two terms.
    assert abs(r) == 2 and abs(s) == 3
    mate = {}
    for d in (r,s):
        classes = [[e for e in E if e % abs(d) == i] for i in range(abs(d))]
        occupied = [c for c in classes if c]
        assert len(occupied) >= 2
        if any(len(c) == 1 for c in occupied):
            return "singleton"
        assert sorted(map(len, occupied)) == [2,2]
        mate[d] = {e: sum(c)-e for c in occupied for e in c}
    a, b = mate[r][0], mate[s][0]
    if a == b:
        assert -a//r != -a//s
        return "same_pair"
    h = mate[r][b]
    assert mate[s][a] == h and set(E) == {0,a,b,h}
    # Two computations of the exponent of alpha in c_h/c_0.
    j = (-a)//r + (a-h)//s
    k = (-b)//s + (b-h)//r
    assert (j-k)*r*s == (h-a-b)*(s-r)
    if j != k:
        return "inconsistent_cycle"
    assert h == a+b and j == (-a)//r + (-b)//s
    # Evaluate W(alpha)/c_0 as a Laurent polynomial in alpha.
    i1, i2 = a-a//r, b-b//s
    assert i1 and i2
    assert h+j == i1+i2
    f = Counter([0,h+j])
    f.subtract([i1,i2])
    assert any(f.values())  # (1-alpha^i1)(1-alpha^i2)
    return "nonzero_product"


def multiply(f, E, c, s):
    # Clear the lowest Laurent monomial on every multiplication.
    lo = min(0, s*E[-1])
    terms = [(s*e-lo, v) for e,v in zip(E,c)]
    a = [0]*(len(f) + abs(s)*E[-1])
    for i,v in enumerate(f):
        if v:
            for j,w in terms:
                a[i+j] += v*w
    return a


def divides(E, c, d, powers):
    # Gauss's lemma applies since the denominator content divides the numerator content.
    f = [1]
    for s in powers:
        f = multiply(f, E, c, s)
    terms = [(e*d,v) for e,v in zip(E,c)]
    n = E[-1]*d
    for i in reversed(range(n,len(f))):
        if f[i]:
            q,rem = divmod(f[i],c[-1])
            if rem:
                return False
            for j,v in terms:
                f[i-n+j] -= q*v
    return not any(f)


def main():
    rows = []
    patterns = list(offsets(48))
    for eps in product((-1,1), repeat=4):
        signs = dict(zip((1,2,3,6),eps))
        a,b = match(signs, 2), match(signs, 3)
        r,s = 6//a[0], 6//b[0]
        checks = Counter(pairing(E,r,s) for E in patterns)
        rows.append(dict(eps=eps, signed2=a, signed3=b, r=r, s=s, tests=checks))
    # A simultaneous sign reversal gives exactly the same powers.
    masks = [(row["signed2"],row["signed3"]) for row in rows if row["eps"][0] == 1]
    assert len(set(masks)) == 8
    assert set(masks) == {(row["signed2"],row["signed3"]) for row in rows}
    # Separate controls, not restricted to four terms. The product
    # of the four factors (1-2x^(eps_j*j)) has a non-torsion root.
    controls = []
    for i, eps in enumerate(product((1,), (-1,1), (-1,1), (-1,1))):
        f = [1]
        for sign,j in zip(eps,(1,2,3,6)):
            f = multiply(f,(0,1),(1,-2),sign*j)
        E = [j for j,c in enumerate(f) if c]
        c = tuple(f[j] for j in E)
        assert len(E) > 4
        assert all(divides(E,c,d,(d*d,-d*d,1,-1)) for d in (2,3))
        passed = [j for j,(a,b) in enumerate(masks) if
                  divides(E,c,6,a) and divides(E,c,6,b)]
        assert i in passed
        controls.append(passed)
    stats = [Counter() for _ in masks]
    unsigned = Counter()
    tuples = [c for c in product((-2,-1,1,2),repeat=4) if sum(c)]
    for E in offsets(6):
        for c in tuples:
            u,v = (divides(E,c,d,(d*d,-d*d,1,-1)) for d in (2,3))
            unsigned.update(tested=1,d2=int(u),d3=int(v),both=int(u and v))
            for count, (a,b) in zip(stats,masks):
                x,y = divides(E,c,6,a), divides(E,c,6,b)
                expected = E[-1] == 3 and len(set(c)) == 1
                assert (x and y and u and v) == expected
                count.update(d2=int(x),d3=int(y),both=int(x and y),
                             both_and_unsigned=int(x and y and u and v))
    print('{')
    print('  "signed_matching_and_preimage_checks": [')
    print(',\n'.join('    '+dumps(row) for row in rows))
    print('  ],')
    print('  "preimage_exponent_patterns": %d,' % len(patterns))
    print('  "polynomial_exponent_patterns": %d,' % len(list(offsets(6))))
    print('  "coefficient_quadruples": %d,' % len(tuples))
    print('  "reciprocal_inclusive": '+dumps(unsigned)+',')
    print('  "control_passing_sign_indices": '+dumps(controls)+',')
    print('  "signed_polynomial_counts": [')
    print(',\n'.join('    '+dumps(dict(eps=eps, **stats[i])) for i,eps in
                      enumerate(product((1,), (-1,1), (-1,1), (-1,1)))))
    print('  ]')
    print('}')


if __name__ == "__main__":
    main()
