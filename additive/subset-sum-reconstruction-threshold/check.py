"""Enumerate signed classes, testing translated supports by their intrinsic center."""
from itertools import combinations
from math import gcd, prod
import json


def translate(bits, delta, modulus):
    offset = delta % modulus
    return ((bits << offset) | (bits >> (modulus-offset))) & ((1 << modulus)-1)


def support(coins, modulus):
    bits = 1
    for a in coins:
        moved = translate(bits, a, modulus)
        if bits & moved:
            return None
        bits |= moved
    return bits


def conditions(n, modulus):
    for h in range(1, n+1):
        m = (1 << h)+1
        if modulus % m or modulus//m < (1 << (n-h)):
            continue
        if sum(gcd(u, m) == 1 for u in range(1, m)) > 2*h:
            yield h


def fiber_prediction(a, modulus):
    signed = set(a)
    factors = {}
    for c in a:
        m = modulus//gcd(c, modulus)
        h = (m-1).bit_length()-1
        if h < 1 or (1 << h)+1 != m:
            continue
        orbit = {(c*(1 << j)) % modulus for j in range(h)}
        if {min(x, modulus-x) for x in orbit} <= signed:
            phi = sum(gcd(u,m)==1 for u in range(1,m))
            factors[m] = phi//(2*h)
    return prod(factors.values())


def enumerate_classes(n, modulus):
    table = {}
    candidates = injective = repeats = 0
    for a in combinations(range(1, (modulus+1)//2), n):
        candidates += 1
        bits = support(a, modulus)
        if bits is None:
            continue
        injective += 1
        canon = translate(bits, -pow(2, -1, modulus)*sum(a), modulus)
        if canon in table:
            table[canon][1] += 1
            repeats += 1
        else:
            table[canon] = [a,1]
    for representative, cardinality in table.values():
        assert fiber_prediction(representative, modulus) == cardinality
    assert bool(repeats) == bool(list(conditions(n, modulus))), (n, modulus)
    return candidates, injective, repeats


def equal_witness(n, h, modulus):
    m = (1 << h)+1
    q = modulus//m
    forbidden = {s * (1 << j) % m for s in (1,-1) for j in range(h)}
    u = next(x for x in range(1, m) if gcd(x, m)==1 and x not in forbidden)
    # This subset of the second block sums to (1-u)*q inside the subgroup.
    r = (pow(u, -1, m)-1) % m
    assert r < m-1
    tail = [1 << i for i in range(n-h)]
    first = tail + [q*(1 << j) % modulus for j in range(h)]
    second = tail + [((-1 if (r >> j) & 1 else 1)*q*u*(1 << j)) % modulus
                     for j in range(h)]
    bits = support(first, modulus)
    assert bits is not None and bits == support(second, modulus)
    key = lambda a: sorted(min(c, modulus-c) for c in a)
    assert key(first) != key(second)
    return dict(n=n, modulus=modulus, shift=modulus-(1 << n), h=h, u=u,
                count=bits.bit_count(), first=first, second=second)


def main():
    tests = candidates = injective = repeats = 0
    ambiguous = []
    for modulus in range(3, 56, 2):
        for n in range(1, 6):
            if (1 << n) > modulus:
                continue
            a, b, c = enumerate_classes(n, modulus)
            candidates += a
            injective += b
            repeats += c
            tests += 1
            if c:
                ambiguous.append([n, modulus, c])
    witnesses = []
    for n in range(4, 14):
        # Search shifts using the divisor criterion; exhibit literal equality independently.
        modulus = next(N for N in range((1 << n)+3, 3*(1 << n)+5, 2)
                       if list(conditions(n,N)))
        if n >= 7:
            assert modulus == ((1 << (n//2))+1)*((1 << ((n+1)//2))+1)
        witnesses.append(equal_witness(n, next(conditions(n,modulus)), modulus))
    print(json.dumps(dict(all_odd_moduli_through=55, signed_sizes_through=5,
                          parameter_pairs=tests, classes_checked=candidates,
                          injective_classes=injective, additional_shared_classes=repeats,
                          ambiguous_parameters=ambiguous, first_after_single_hole=witnesses),indent=2))


if __name__ == '__main__':
    main()
