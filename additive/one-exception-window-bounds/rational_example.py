"""Evaluate the two interval-convolution densities with exact fractions."""
from fractions import Fraction as F
from itertools import product
import json

core = [(F(0), F(1, 2), F(4, 3))]
outlier = [(F(1, 2), F(1), F(1))]
full = core + outlier


def reflected(terms):
    return [(-hi, -lo, value) for lo, hi, value in terms]


def convolution(first, second, x):
    return sum(a*b*max(0, min(hi, x-l) - max(lo, x-h))
               for (lo, hi, a), (l, h, b) in product(first, second))


def record():
    differences = [convolution(full, reflected(full), x) -
                   convolution(core, reflected(core), x)/2
                   for x in [F(i, 2) for i in range(-2, 3)]]
    sums = [convolution(full, full, F(i, 2)) for i in range(5)]
    p, u = F(2, 3), F(1, 2)
    assert differences == [0, F(2, 3), F(17, 18), F(2, 3), 0]
    assert sums == [0, F(8, 9), F(4, 3), F(1, 2), 0]
    assert (p+u)**2 > F(4, 3) and p*p/2+2*p*u+u*u == F(41, 36)
    return dict(difference_knots=list(map(str, differences)), sum_knots=list(map(str, sums)),
                mass=str(p+u), scalar=str(p*p/2+2*p*u+u*u))


if __name__ == '__main__':
    print(json.dumps(record(), indent=2))
