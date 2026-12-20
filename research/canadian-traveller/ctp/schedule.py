"""Rational cap schedule. There is no floating point in the online strategy."""
from fractions import Fraction
from math import isqrt

RATIO = Fraction(8, 7)


def precision(nedges):
    """Smallest b with 2**b >= 128 max(1,|E|)."""
    return (128 * max(1, nedges) - 1).bit_length()


def shift(j, bits, ratio=RATIO):
    """Upper approximation to ratio**(j / 2**bits) using b integer roots."""
    if not 0 <= j < 1 << bits:
        raise ValueError("shift index out of range")
    q = 1 << (2 * bits)
    w = q
    for _ in range(bits):
        a, b = (ratio.numerator, ratio.denominator) if j & 1 else (1, 1)
        # ceil(sqrt(a*q*w/b)) = 1 + floor(sqrt((a*q*w-1)//b))
        w = isqrt((a*q*w - 1) // b) + 1
        j >>= 1
    return Fraction(w, q)


def mode(bitsource, bits):
    """Round 2/3 to a dyadic probability. The direction stays fixed per phase."""
    m = 1 << bits
    if bitsource.getrandbits(bits) < (2*m + 1) // 3:
        return "right" if bitsource.getrandbits(1) else "left"
    return "exit"


def grid(first, distance, ratio=RATIO):
    """First scheduled cap >= distance. Jump over phases with no feasible walk."""
    if first <= 0 or ratio <= 1:
        raise ValueError("expected a positive first cap and a ratio above one")
    if first >= distance:
        return first
    low, high = 0, 1
    while first * ratio**high < distance:
        low, high = high, high * 2
    while high - low > 1:
        mid = (high + low) // 2
        if first * ratio**mid < distance:
            low = mid
        else:
            high = mid
    return first * ratio**high
