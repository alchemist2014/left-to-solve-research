"""Independent finite enumerations for the dyadic defect theorems (Python 3.9+)."""
from collections import Counter
from functools import lru_cache
from math import gcd
import json


def bounded_sets(n, limit):
    def extend(coins, total, support):
        left = n-len(coins)
        if left == 0:
            yield coins
            return
        start = coins[-1]+1 if coins else 1
        end = (limit-total-left*(left-1)//2)//left
        for a in range(start, end+1):
            shifted = support << a
            if not shifted & support:
                yield from extend(coins+(a,), total+a, support | shifted)
    return extend((), 0, 1)


def check_rigidity():
    rows = []
    for n, limit in enumerate([34, 34, 48, 64, 72, 85, 136], start=1):
        found = 0
        for coins in bounded_sets(n, limit):
            length = sum(coins)+1
            h = length-2**n
            for i, a in enumerate(coins, start=1):
                odd = sum(((length-1-r)//a+1) % 2 for r in range(a))
                rem = length % (2*a)
                assert odd == min(rem, 2*a-rem) <= h
                if 2**i >= 10*h:
                    assert 0 <= (a-2**(i-1))*2**(n-i) <= h
            found += 1
        rows.append(dict(n=n, total_at_most=limit, sets=found))
    return rows


@lru_cache(None)
def with_total(n, total):
    if n == 0:
        return [((), 1)] if total == 0 else []
    count = 2**n
    h = total+1-count
    if h < 0:
        return []
    # Variance and prefix capacity give bounds independent of the classification.
    minimum = max(n, (count*count-1+3*total-1)//(3*total))
    maximum = total-(count//2-1)
    result = []
    for a in range(minimum, maximum+1):
        rem = (total+1) % (2*a)
        if min(rem, 2*a-rem) > h:
            continue
        for prefix, bits in with_total(n-1, total-a):
            if prefix and prefix[-1] >= a:
                continue
            if not bits & (bits << a):
                result.append((prefix+(a,), bits | (bits << a)))
    return result


def stable_count(h):
    if h == 0:
        return 1
    k, s = (10*h-1).bit_length(), h.bit_length()
    modulus = 2**k

    def visit(v, low, left):
        if v < k:
            step = 2**(v+1)
            return sum(visit(v+1, low+[(2*c+1)*2**v], left-c*step)
                       for c in range(left//step+1))
        values = {0}
        for a in low:
            values |= {a+x for x in values}
        minimum = {x % modulus: x for x in values}
        assert len(values) == len(minimum) == modulus
        shifts = [d for d in range(left+1)
                  if all(minimum[(x+d) % modulus] <= x+d for x in values)]
        coefficients = Counter({0: 1})
        for t in range(s):
            updated = Counter()
            for weight, multiplicity in coefficients.items():
                for d in shifts:
                    value = weight+d*2**t
                    if value > left:
                        break
                    updated[value] += multiplicity
            coefficients = updated
        return coefficients[left]

    return visit(0, [], h)


def appendix_family():
    rows = []
    for n in range(8, 15):
        modulus = 2**n+9
        coins = [3, 6, 12, 24] + [2**i for i in range(4,n)]
        sums = {0}
        for a in coins:
            sums |= {(x+a) % modulus for x in sums}
        assert len(sums) == 2**n
        radii = []
        for multiplier in range(1, modulus):
            if gcd(multiplier, modulus) == 1:
                residues = [(a*multiplier) % modulus for a in coins]
                radii.append(max(min(r, modulus-r) for r in residues))
        assert 3*min(radii) >= modulus
        rows.append(dict(n=n, modulus=modulus, units=len(radii), least_radius=min(radii)))
    return rows


def check_small_shift_and_sharpness():
    unit_count = 0
    for n in range(2, 13):
        modulus = 2**n + 1
        for multiplier in range(1, modulus):
            if gcd(multiplier, modulus) == 1:
                residues = [(multiplier << j) % modulus for j in range(n)]
                assert 5 * max(min(r, modulus-r) for r in residues) >= 2 * modulus
                unit_count += 1

    examples = 0
    for u in range(1, 17):
        for difference in range(1, 70, 2):
            n = u + difference
            modulus = 2**n + 2**u - 1
            multiplier = (2**difference + 1) // 3
            assert gcd(multiplier, modulus) == 1
            residues = [(multiplier << j) % modulus for j in range(n)]
            radius = max(min(r, modulus-r) for r in residues)
            assert 3 * radius == modulus + 2**(difference-1)
            examples += 1
    return dict(units_modulo_two_to_n_plus_one=unit_count, sharpness_examples=examples)


if __name__ == '__main__':
    counts = [stable_count(h) for h in range(21)]
    direct = []
    for h in range(13):
        base = (10*h-1).bit_length()+h.bit_length()+1 if h else 1
        for n in (base, base+1):
            count = len(with_total(n, 2**n-1+h))
            assert count == counts[h]
            direct.append(dict(h=h, n=n, sets=count))
    print(json.dumps(dict(rigidity=check_rigidity(), stable_counts=counts,
                          direct_counts=direct, modular_checks=appendix_family(),
                          small_shift_and_sharpness=check_small_shift_and_sharpness()), indent=2))
