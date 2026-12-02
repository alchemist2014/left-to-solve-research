"""Scan all endpoint triples directly, without the offset inequalities."""
from itertools import product
import json
from math import gcd


def exact_above_interval(length, modulus, upper):
    mask = (1 << modulus) - 1
    occupied = (1 << length) - 1
    for a in upper:
        translated = ((occupied << a) & mask) | (occupied >> (modulus - a))
        if occupied & translated:
            return False
        occupied |= translated
    return True


def is_first_model(coins, modulus, half_shift):
    # A first-kind representative at these ranks contains 1. Normalize each
    # possible preimage of that coin and independently choose centered signs.
    for coin in coins:
        if gcd(coin, modulus) != 1:
            continue
        unit = pow(coin, -1, modulus)
        centered = sorted(min(a * unit % modulus, -a * unit % modulus) for a in coins)
        total = 0
        for j, value in enumerate(centered):
            increment = value - (1 << j)
            if not total <= increment < half_shift:
                break
            total += increment
        else:
            return True
    return False


def scan(n, t):
    length = 1 << (n - 3)
    modulus = 8 * length + t
    powers = [1 << i for i in range(n - 3)]
    counts = dict(eligible=0, exact=0, outside=0)
    for b, x, y, z in product((1, 3), range(t + 1), range(t + 1), range(t // 2)):
        if not (x % 2 or y % 2 or z % 2):
            continue
        upper = [b * length + x, 2 * length + y, 4 * length + z]
        counts['eligible'] += 1
        if exact_above_interval(length, modulus, upper):
            counts['exact'] += 1
            if not is_first_model(powers + upper, modulus, t // 2):
                counts['outside'] += 1
    assert (counts['outside'] > 0) == (t == 12)
    return dict(n=n, t=t, **counts)


if __name__ == '__main__':
    print(json.dumps([scan(n, t) for n in (10, 11) for t in range(2, 13, 2)], indent=2))
