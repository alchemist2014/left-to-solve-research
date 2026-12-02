"""Compare the packaged solver with a direct folded-orbit census and exact bounds."""

from fractions import Fraction
from math import gcd
import json
from optimal import radius


def census(degree):
    q = (1 << degree) + 1
    unseen = bytearray([1]) * ((q + 1) // 2)
    best = q
    count = 0
    for start in range(1, len(unseen)):
        if not unseen[start] or gcd(start, q) != 1:
            continue
        count += 1
        x = start
        maximum = start
        while unseen[x]:
            unseen[x] = 0
            maximum = max(maximum, x)
            x = min(2*x, q-2*x)
        best = min(best, maximum)
    return best, count


def dyadic_interval(word):
    m = len(word)
    numerator = int(word, 2)
    return Fraction(numerator, 2**m), Fraction(numerator + 1, 2**m)


def word_substitute(word):
    return "".join("10" if c == "1" else "01" for c in word)


def check():
    direct = []
    for n in range(1, 24):
        optimum, count = census(n)
        candidate, leader, rank = radius(n)
        assert candidate == optimum
        direct.append([n, optimum, leader, rank, count])

    word = "0"
    for _ in range(8):
        word = word_substitute(word)
    lo, hi = dyadic_interval(word)
    finite_sides = 0
    witness_values = 0
    for n in range(1, 195):
        h = n & -n
        if h > 64:
            continue
        q = (1 << n) + 1
        winner, leader, rank = radius(n)
        x = winner
        for _ in range(n):
            assert x <= winner
            x = min(2*x, q-2*x)
        assert x == winner and gcd(winner, q) == 1
        witness_values += n
        norm = Fraction(winner, q)
        assert norm < lo if n == h else norm > hi
        # First h fractional bits of every optimum agree with the Thue-Morse constant.
        assert (winner << h) // q == int(word[:h], 2)
        finite_sides += 1
    return dict(direct_orbit_census=direct, distinct_unit_orbits=sum(r[-1] for r in direct),
                exact_limit_side_checks=finite_sides, exact_witness_entries=witness_values)


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
