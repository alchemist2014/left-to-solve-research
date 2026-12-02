"""Exact small checks for the worked +3 certificate."""

from collections import Counter
from itertools import combinations
import json
from math import comb


def product(left, right):
    result = Counter()
    for x, a in left.items():
        for y, b in right.items():
            result[x + y] += a * b
    return +result


def centered(x, modulus):
    residue = x % modulus
    return min(residue, modulus - residue)


def check_three():
    f = Counter({-1: 1, 0: 1, 1: 1})
    squared_input = {2 * j: c for j, c in f.items()}
    assert product(squared_input, {0: 1, 1: 1}) == product(f, {-1: 1, 2: 1})
    results = []
    for n in range(1, 7):
        modulus = 2**n + 3
        full = (1 << modulus) - 1
        exact = 0
        max_variation = 0
        for coins in combinations(range(1, modulus // 2 + 1), n):
            occupied = 1
            for coin in coins:
                translated = ((occupied << coin) & full) | (occupied >> (modulus - coin))
                if occupied & translated:
                    break
                occupied |= translated
            else:
                exact += 1
                doubled = {centered(2 * x, modulus) for x in coins}
                variation = len(doubled.symmetric_difference(coins))
                assert variation <= 16
                max_variation = max(max_variation, variation)
        results.append(dict(rank=n, tested=comb(modulus // 2, n), exact=exact,
                            maximum_signed_variation=max_variation))
    return results


if __name__ == "__main__":
    print(json.dumps(check_three(), indent=2))
