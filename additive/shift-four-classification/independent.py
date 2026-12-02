"""Shift-four independent certificates. Standard library only."""
from collections import Counter
from math import gcd
import json


def signed(value, modulus):
    return min(value % modulus, -value % modulus)


def enumeration(n):
    """A prefix extends by a iff a is absent from its ternary difference set."""
    modulus = 2**n + 4
    half = modulus // 2
    full = (1 << modulus) - 1
    centered = (1 << (half + 1)) - 2
    units = [u for u in range(1, modulus, 2) if gcd(u, modulus) == 1]
    classified = {}
    for clips in (1, 2):
        coins = [2**i + int(i >= n-clips) for i in range(n)]
        family = {tuple(sorted(signed(u*a, modulus) for a in coins)) for u in units}
        assert len(units) == 4*len(family)
        for system in family:
            assert system not in classified
            classified[system] = 'one increment' if clips == 1 else 'two increments'
    totals = Counter()
    exceptions = []

    def rotate(mask, shift):
        # modulus-bit mask; shift is strictly between zero and modulus.
        return ((mask << shift) & full) | (mask >> (modulus-shift))

    def extend(prefix, differences, eligible):
        needed = n - len(prefix)
        while eligible.bit_count() >= needed:
            bit = eligible & -eligible
            a = bit.bit_length()-1
            eligible ^= bit
            current = prefix+(a,)
            if needed > 1:
                expanded = differences | rotate(differences, a) | rotate(differences, modulus-a)
                extend(current, expanded, eligible & ~expanded)
                continue
            kernel = half == a
            one_odd = sum(x % 2 for x in current) == 1
            if kernel or one_odd:
                label = 'intersection' if kernel and one_odd else ('kernel only' if kernel else 'one odd only')
            else:
                label = classified.get(current, 'exception')
            totals[label] += 2**(n-kernel)
            if label == 'exception':
                exceptions.append(current)

    extend((), 1, centered)
    h = 2**(n-2)
    phi = sum(gcd(x, h+1) == 1 for x in range(1, h+1))
    base = h*phi//(2*(n-2))
    overlap = 2*(h+1)*h*base
    predicted = {
        'intersection': overlap,
        'kernel only': 4*h*h*base-overlap,
        'one odd only': 4*(h+1)*h*base-overlap,
        'one increment': 2**(n-1)*phi,
        'two increments': 2**(n-1)*phi,
    }
    assert all(totals[key] == value for key,value in predicted.items())
    assert len(exceptions) == (2 if n == 5 else 0)
    if exceptions:
        source_example = (1,6,11,13,15)
        assert set(exceptions) == {tuple(sorted(signed(u*a,modulus) for a in source_example))
                                   for u in units}
    return dict(n=n, counts=dict(sorted(totals.items())), total=sum(totals.values()),
                exceptions=exceptions)


def carry_witnesses():
    # Check every proper divisor g>=5, including divisors eliminated earlier by the norm.
    from math import isqrt
    tests = 0
    divisors = 0
    for m in range(4, 37):
        h = 2**m
        q = h+1
        gs = {d for e in range(1,isqrt(q)+1) if q%e == 0 for d in (e,q//e) if 5<=d<q}
        for g in sorted(gs):
            divisors += 1
            for j in range(1,m):
                if j == m-1:
                    candidates = [h//2]
                elif j == m-2:
                    candidates = [3*h//4]
                else:
                    first = (3*h//8 + (1<<j)-1) >> j
                    if not first % 2:
                        first += 1
                    candidates = [(first+2*i) << j for i in range(3)]
                assert all(g<x<h and x & -x == 1<<j for x in candidates)
                assert any(x % g not in (0,g-1) for x in candidates)
                tests += 1
    return dict(degrees=[4,36],divisors=divisors,witnesses=tests)


if __name__ == '__main__':
    print(json.dumps(dict(exhaustive=[enumeration(n) for n in range(4,8)],
                          carry_indices=carry_witnesses()),indent=2))
