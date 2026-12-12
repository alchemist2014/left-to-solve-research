"""Exact certificates for the digit-tree estimates in RESULT.md (Python 3)."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import factorial, log


@cache
def cosine_majorant(x):
    """Upper bound for |cos(pi*x)| at a rational point, using exact arithmetic."""
    x %= 1
    t = min(x, 1 - x) * F(333, 106)
    return sum((-1)**j * t**(2*j) / factorial(2*j) for j in range(5))


def two_largest_mean(values):
    return sum(sorted(values)[-2:]) / 2


def grid_check(p, slope, contraction, divisions=2000):
    def weight(x):
        return 1 - slope * (x - F(1, 2))**2

    def residual(x):
        children = [(x + j) / p for j in range(p)]
        return (two_largest_mean(cosine_majorant(y) * weight(y) for y in children)
                - contraction * weight(x))

    grid_max = max(residual(F(j, divisions)) for j in range(divisions // 2 + 1))
    # |W'| <= slope, W <= 1, |cos(pi*y)| is pi-Lipschitz.
    lip = (F(22, 7) + slope) / p + contraction * slope
    upper = grid_max + lip / (2 * divisions)
    assert upper < 0, (p, upper)
    return upper


def mixed_check(divisions=2000):
    def branch(x, first, second):
        def child(y):
            return cosine_majorant(first * y) * two_largest_mean(
                cosine_majorant(second * (y + j) / 3) for j in range(3))
        return two_largest_mean(child((x + j) / 3) for j in range(3))

    worst = max(branch(F(j, divisions), first, second)
                for j in range(divisions // 2 + 1)
                for first, second in product((1, 2), repeat=2))
    lip = 2 * F(22, 7) * (F(1, 3) + F(1, 9))
    upper = worst + lip / (2 * divisions)
    assert upper < F(37, 50), upper
    return upper


def check_linearization(p, g, k, digits):
    """Check inverse tables, the affine lift, and regular branching for each orbit."""
    h = g**(p - 1)
    p_to_s = p
    while (h - 1) % (p_to_s * p) == 0:
        p_to_s *= p
    s = 0
    while p**s < p_to_s:
        s += 1
    period = p**k
    modulus = p_to_s * period
    low = (k + 1) // 2
    high = k - low
    scale = p**low
    high_modulus = p**high
    lift = (pow(h, scale, modulus) - 1) // (p_to_s * scale)

    def digit_blocks(positions):
        return [sum(d * p**i for i, d in enumerate(ds)) for ds in product(*positions)]

    low_blocks = digit_blocks(digits[:low])
    high_blocks = digit_blocks(digits[low:])
    for c in range(p - 1):
        start = pow(g, c, modulus)
        r = start % p_to_s
        inverse = {}
        value = start
        for exponent in range(period):
            inverse[(value - r) // p_to_s] = exponent
            value = value * h % modulus
        assert value == start and len(inverse) == period

        slopes = []
        for a in low_blocks:
            slope = pow(lift * (r + p_to_s * a), -1, high_modulus)
            slopes.append(slope)
            for b in high_blocks:
                assert inverse[a + scale * b] == (inverse[a] + scale * slope * b) % period

        for j in range(s, high):
            counts = {}
            for slope in slopes:
                children = counts.setdefault(slope % p**j, {})
                key = slope % p**(j + 1)
                children[key] = children.get(key, 0) + 1
            for children in counts.values():
                assert len(children) == len(digits[j - s]) and len(set(children.values())) == 1


def exponent(p, beta):
    return (log(2, p) - beta) / (1 - beta)


if __name__ == '__main__':
    for p, slope, kappa in ((3, F(7, 10), F(4, 5)), (5, F(21, 100), F(23, 25))):
        residual = grid_check(p, slope, kappa)
        beta = -log(kappa, p) / 2
        print(f'base {p}: certified residual upper bound {float(residual):.8f} (rounded), '
              f'interval exponent {exponent(p, beta):.10f}')
    two_steps = mixed_check()
    beta = -log(F(37, 50), 3) / 4
    print(f'variable ternary masks: two-step upper {float(two_steps):.8f}, '
          f'interval exponent {exponent(3, beta):.10f}')
    for p, g, k in ((3, 2, 7), (3, 8, 7), (5, 2, 5), (5, 7, 5), (7, 6, 4)):
        digits = [((i + 1) % p, (2 * i + 2) % p) for i in range(k)]
        digits = [ds if ds[0] != ds[1] else (0, 1) for ds in digits]
        check_linearization(p, g, k, digits)
    print('All five modular orbit, affine lift, and tree checks passed.')
