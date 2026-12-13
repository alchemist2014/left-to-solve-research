"""All masks of degree 1 through 8. Python 3.9+, standard library."""
from collections import Counter
from itertools import product
from json import dumps
from math import lcm

K = 8
digits = (-1, 0, 1)


def quotient(a, b):
    """Exact division by a monic polynomial (constant coefficient first)."""
    assert b[-1] == 1
    if len(a) < len(b):
        return None
    a = list(a)
    q = [0] * (len(a) - len(b) + 1)
    for j in reversed(range(len(q))):
        q[j] = a[j + len(b) - 1]
        for i, c in enumerate(b):
            a[i + j] -= q[j] * c
    return None if any(a) else q


def cyclotomics():
    # n / phi(n)^2 <= 2, so no order above 2*K*K is needed.
    phi = {}
    for n in range(1, 2*K*K + 1):
        f = [-1] + [0]*(n-1) + [1]
        for d in range(1, n):
            if n % d == 0:
                f = quotient(f, phi[d])
                assert f is not None
        assert f[-1] == 1
        phi[n] = f
    return {n: f for n, f in phi.items() if len(f) <= K+1}


def factors(U, phi):
    f = [int(i in U) for i in range(U[-1]+1)]
    out = Counter()
    for n, g in phi.items():
        while (q := quotient(f, g)) is not None:
            out[n] += 1
            f = q
    return out


def verify_word(x, U):
    # Check the two binary sequences directly, including wraparound.
    n = len(x)
    assert all(c in digits for c in x)
    a = [int(c == 1) for c in x]
    b = [int(c == -1) for c in x]
    for j in range(n):
        assert sum(a[(j+e) % n] for e in U) == sum(b[(j+e) % n] for e in U)
    assert all(x != x[t:] + x[:t] for t in range(1, n))


def witness(n):
    # Product over prime divisors p of (1 - X^(n/p)), modulo X^n - 1.
    x = [1] + [0]*(n-1)
    for p in range(2, n+1):
        if n % p == 0 and all(p % q for q in range(2, p)):
            x = [c - x[(i - n//p) % n] for i, c in enumerate(x)]
    return x


def cycles(U):
    # A valid start state has at most one successor and one predecessor.
    k = U[-1]
    seen = set()
    count = Counter()
    for start in product(digits, repeat=k):
        if start in seen:
            continue
        x, path = start, []
        while x is not None and x not in seen:
            seen.add(x)
            path.append(x)
            t = -sum(x[i] for i in U[:-1])
            x = x[1:] + (t,) if t in digits else None
        if x == start:
            count[len(path)] += 1
            verify_word([s[0] for s in path], U)
        else:
            assert x not in path  # no transient prefix on a returning path
    assert len(seen) == 3**k and count[1] == 1
    return count


def main():
    phi = cyclotomics()
    rows, totals = [], []
    for k in range(1, K+1):
        stats = Counter()
        for bits in product((0, 1), repeat=k-1):
            U = [0] + [i+1 for i, b in enumerate(bits) if b] + [k]
            f, c = factors(U, phi), cycles(U)
            period = lcm(*f)
            assert all(period % t == 0 for t in c)
            for n in f:
                verify_word(witness(n), U)
                assert n in c
            assert period == lcm(*c)
            rows.append([U, sorted(f.items()), period, sorted(c.items())])
            stats.update(masks=1, states=3**k, cycles=sum(c.values()),
                         returning=sum(t*m for t, m in c.items()),
                         witnesses=len(f), repeated=int(any(m>1 for m in f.values())),
                         only_zero=int(period == 1), unattained=int(period not in c))
        totals.append(dict(k=k, **stats))
    print('{')
    total = {s: sum(t[s] for t in totals) for s in stats}
    print('  "totals": '+dumps(total)+',')
    print('  "by_degree": [')
    print(',\n'.join('    '+dumps(t) for t in totals))
    print('  ],')
    print('  "columns": ["U","[order,multiplicity] pairs","lcm","[period,cycle count] pairs"],')
    print('  "masks": [')
    print(',\n'.join('    '+dumps(row, separators=(',', ':')) for row in rows))
    print('  ]')
    print('}')


if __name__ == "__main__":
    main()
