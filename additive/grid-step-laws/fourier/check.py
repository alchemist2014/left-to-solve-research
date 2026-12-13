"""Finite Fourier sample checks. Python 3.9+, standard library."""
from collections import Counter
from itertools import product
from json import dumps
from math import gcd


def six_cells():
    counts = Counter()
    for w in product(range(7), repeat=6):
        counts["tested"] += 1
        # Evaluate sum w_j z^j exactly in Z[z]/(z^2-z+1), by Horner.
        a, b = 0, 0
        for n in w[::-1]:
            a, b = n-b, a+b
        if a or b:
            continue
        counts["vanishing"] += 1
        # Cancel opposite pairs first, then test the residual triple.
        pair = [min(w[i], w[i+3]) for i in range(3)]
        left = [w[i]-pair[i % 3] for i in range(6)]
        assert left == left[:2]*3 and min(left) == 0
        counts["mixed"] += int(any(left) and any(pair))
        if w[5] == 0:
            counts["last_empty"] += 1
            assert left[1] == 0 and left[0] == w[2]
            assert sum((-1)**j * n for j,n in enumerate(w)) == 3*w[2]
            if w[4] == 0:
                assert not any(left)
    return counts


def split(n):
    i = j = 0
    while n % 2 == 0:
        i += 1
        n //= 2
    while n % 3 == 0:
        j += 1
        n //= 3
    return i, j, n


def orders():
    counts = Counter()
    bases = {n for n in range(1, 19) if gcd(n, 6) == 1}
    for m in [0, *range(2, 730)]:  # m=0 denotes the interval line.
        u, v, core = split(m or 1)
        neg = False
        for base in sorted(bases | {core}):
            q = {}
            for i, j in product(range(10), range(9)):
                t = base * 2**i * 3**j
                omitted = bool(m and t % m == 0)
                q[t] = int(not omitted) - sum(q[t//d] for d in (2,3,6) if t%d == 0)
                # Compare with the difference of two parity indicators.
                assert q[t] == int(i%2 == j%2 == 0) - int(
                    omitted and (i-u)%2 == (j-v)%2 == 0)
                neg |= q[t] < 0
                counts["samples"] += 1
                if i:
                    continue
                if not omitted:
                    assert q[t] == int(j%2 == 0)
                if m and (u or core != 1):
                    # Order of the added factor (1+exp(pi*i*t/m))/2.
                    order = q[t] + int(t % (2*m) == m)
                    if j%2 == 0:
                        assert order > 0
                        counts["required_zero_samples"] += 1
                        counts["new_zeros"] += int(q[t] == 0)
                    elif base == 1:
                        assert order == 0
                        counts["preserved_nonzeros"] += 1
            if m and base == core:
                assert q[m] == -int(bool(u%2 or v%2))
                if u == 0 and core == 1 and v%2:
                    assert q[m//3] == 1 and q[m] == -1
        if m:
            counts["digit_counts"] += 1
            counts["negative_at_first_omission"] += int(neg)
            assert neg == bool(u%2 or v%2)
    return counts


def digits():
    rows = []
    for s in range(1, 5):
        B = {sum(n*9**j for j,n in enumerate(ds)) for ds in product(range(3), repeat=s)}
        assert len(B)**2 == 9**s
        assert {a+3*b for a in B for b in B} == set(range(9**s))
        assert {3*b for b in B} & B == {0}
        rows.append([s, len(B), 9**s])
    return rows


if __name__ == "__main__":
    print(dumps(dict(cells=six_cells(), orders=orders(),
                     base_nine_depth_size_outputs=digits()), indent=2))
