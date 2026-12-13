"""Trinomial divisibility and root-implication check, Python 3.9+."""
from collections import Counter
from itertools import product
from json import dumps
from math import gcd


def mul(f, g):
    # Sparse dictionaries indexed by exponents.
    ans = Counter()
    for j, a in f.items():
        for k, b in g.items():
            ans[j+k] += a*b
    return {i: v for i, v in ans.items() if v}


def remainder(f, g):
    """Integer division, g monic. Leave inputs alone."""
    n = max(g)
    assert g[n] == 1
    coeff = [0]*(max(f, default=0)+1)
    for j, v in f.items():
        coeff[j] = v
    tail = [(i, z) for i, z in g.items() if i != n]
    for j in reversed(range(n, len(coeff))):
        if coeff[j]:
            for i, z in tail:
                coeff[j-n+i] -= coeff[j]*z
    return {j: z for j, z in enumerate(coeff[:n]) if z}


def test(T, d):
    """Return (D divides N, D divides N^2) for the scaled product."""
    D = {d*i: v for i, v in T.items()}
    N = {0: 1}
    for step in (d*d, -d*d, 1, -1):
        lo = min(i*step for i in T)
        N = mul(N, {i*step-lo: v for i, v in T.items()})
    # Substitute x=y/c with c the leading coefficient of D and clear scalars.
    # Then c^(deg D - 1) D(y/c) is monic over Z.
    h, M = max(D), max(N)
    c = D[h]
    G = {i: z*c**(h-1-i) for i, z in D.items() if i < h}
    G[h] = 1
    A = {i: z*c**(M-i) for i, z in N.items()}
    R = remainder(A, G)
    return not R, not remainder(mul(R, R), G)


def main():
    digits = (-3, -2, -1, 1, 2, 3)
    coefficients = [abc for abc in product(digits, repeat=3) if sum(abc)]
    rows, total = [], Counter()
    for v in range(2, 11):
        for u in range(1, v):
            if gcd(u, v) != 1:
                continue
            counts = Counter()
            for a, b, c in coefficients:
                T = {0: a, u: b, v: c}
                div2, root2 = test(T, 2)
                div3, root3 = test(T, 3)
                assert div2 == root2 == (v == 2 and a == b == c)
                assert div3 == root3 == (v == 2 and a == c and 2*a == b)
                assert not (root2 and root3)
                counts.update(tested=1, div2=int(div2), div3=int(div3),
                              both_div=int(div2 and div3), root2=int(root2),
                              root3=int(root3), both_root=int(root2 and root3))
            total.update(counts)
            rows.append([u, v, *counts.values()])
    four = {i: 1 for i in range(4)}
    for d in (2, 3):
        assert test(four, d) == (True, True)
    print('{')
    print('  "coefficient_triples": %d, "exponent_pairs": %d,' % (len(coefficients), len(rows)))
    print('  "totals": '+dumps(total)+',')
    print('  "control": "1+x+x^2+x^3 passes both divisibilities",')
    print('  "columns": '+dumps(['u', 'v', *total.keys()])+',')
    print('  "rows": [')
    print(',\n'.join('    '+dumps(row, separators=(',', ':')) for row in rows))
    print('  ]')
    print('}')


if __name__ == '__main__':
    main()
