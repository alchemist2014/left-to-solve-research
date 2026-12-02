"""Exact convolution and tail checks. Standard library only."""
import json
from fractions import Fraction
from itertools import combinations_with_replacement
from math import isqrt


def multiply(left, right):
    product = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            product[i + j] += a * b
    return product


def le_sum_roots(mass, a, b):
    """mass <= sqrt(a)+sqrt(b), using signs before squaring."""
    remainder = mass**2 - a - b
    return remainder <= 0 or remainder**2 <= 4 * a * b


def census(max_size=10):
    sets = widths = thresholds = 0
    for size in range(1, max_size + 1):
        for bits in range(1, 1 << size):
            marks = [i for i in range(size) if bits & (1 << i)]
            if marks[0] or marks[-1] + 1 != size:
                continue
            n = len(marks)
            weights = [int(i in marks) for i in range(size)]
            ordered = multiply(weights, weights)
            occupied = {a+b for a, b in combinations_with_replacement(marks, 2)}
            deficit = n * (n + 1) // 2 - len(occupied)
            diagonal = sum(ordered[2*a] > 1 for a in marks)
            assert sum(max(0, r-2) for r in ordered) == 2*deficit - diagonal
            sets += 1
            for h in range(1, size+2):
                box = [1] * h
                smoothed = multiply(weights, box)
                actual = multiply(smoothed, smoothed)
                tent = [h - abs(i - h + 1) for i in range(2*h-1)]
                assert actual == multiply(ordered, tent)
                assert sum(tent) == h*h and max(tent) == h
                widths += 1
                for g in range(n+1):
                    excess = sum(max(0, r-g) for r in ordered)
                    assert max(actual) <= g*h*h + excess*h
                    # Exact finite numerical test using the cited 1337/1000.
                    assert le_sum_roots(n, Fraction(2000 * g * size, 1337), excess)
                    thresholds += 1
    return dict(max_interval_positions=max_size, nonempty_sets_with_both_endpoints=sets,
                rectangular_smoothing_checks=widths, threshold_width_checks=thresholds)


def tent_checks():
    tested = 0
    for denom in range(1, 20):
        for numer in range(-3*denom, 3*denom+1):
            x = Fraction(numer, denom)
            assert sum(max(0, 1-abs(x-k)) for k in range(-5, 6)) == 1
            tested += 1
    return tested


def constant_checks():
    # If q=floor(10^6*2/sqrt(S)), q/10^6 and (q+1)/10^6 enclose the bound.
    lower_bounds = {'Cloninger-Steinerberger': Fraction(32, 25), 'Tomar': Fraction(1337, 1000)}
    rows = {}
    for name, s in lower_bounds.items():
        q = isqrt((4*10**12*s.denominator) // s.numerator)
        assert q*q*s <= 4*10**12 < (q+1)**2*s
        rows[name] = [q, q+1]
    return rows


if __name__ == '__main__':
    print(json.dumps(dict(census=census(), periodization_grid=tent_checks(),
                          density_intervals_in_millionths=constant_checks()), indent=2))
