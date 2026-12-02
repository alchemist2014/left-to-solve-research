"""Exact checks of valuation clocks and a last-active-bit decomposition."""
from collections import Counter
from fractions import Fraction
from math import gcd
import json


def choices(q, width, phase):
    return [u for u in range(-width*q, width*q+1)
            if u % 2 and phase*u % q == 1]


def clock_checks():
    rows = 0
    for q in (3, 5, 7, 9, 11):
        for width in (2, 4, 8, 16):
            for phase in range(1, q):
                if gcd(phase, q) != 1:
                    continue
                lifts = choices(q, width, phase)
                assert len(lifts) == width
                for carry in range(-width*q+1, width*q, 2):
                    for sign in (-1, 1):
                        destinations = [(carry+sign*u)//2 for u in lifts]
                        assert sorted(y % width for y in destinations) == list(range(width))
                        assert all(2*phase*y % q == (phase*carry+sign) % q for y in destinations)
                        valuations = Counter((abs(y) & -abs(y)).bit_length()-1
                                             for y in destinations if y % width)
                        expected = {j: width//2**(j+1) for j in range(width.bit_length()-1)}
                        assert valuations == expected
                        rows += 1
    return rows


def terminal_rows(q, width, length):
    alphabet = 2*width
    cap = width*q
    states = range(-cap, cap+1)
    shifts = [choices(q, width, pow(2, i, q)) for i in range(length)]
    max_numerators = Counter()
    comparisons = 0
    for seed in states:
        counts = {seed: 1}
        via_last = Counter()
        for i, lifts in enumerate(shifts):
            updated = Counter()
            j = length-i-1
            for c, amount in counts.items():
                if c % 2 == 0:
                    updated[c//2] += alphabet*amount
                    continue
                for sign in (1, -1):
                    for u in lifts:
                        y = (c+sign*u)//2
                        updated[y] += amount
                        if y and y % 2**j == 0:
                            via_last[y//2**j] += amount*alphabet**j
            counts = updated
        assert sum(counts.values()) == alphabet**length
        assert length > cap.bit_length()
        for endpoint in states:
            if endpoint:
                assert counts[endpoint] == via_last[endpoint]
                max_numerators[endpoint] = max(max_numerators[endpoint], counts[endpoint])
                comparisons += 1
    envelope = Fraction(sum(max_numerators.values()), alphabet**length)
    return dict(q=q, lifts=width, length=length, entries= comparisons,
                exact_nonzero_column_envelope=str(envelope))


if __name__ == '__main__':
    cases = [(3, 4, 27), (5, 4, 75), (3, 8, 27)]
    print(json.dumps(dict(clock_rows=clock_checks(),
                          kernels=[terminal_rows(*case) for case in cases]), indent=2))
