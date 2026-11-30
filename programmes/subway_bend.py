"""Exact sign certificates for the straight-segment bending coefficient bound.

The bracket is I0 - (exp(-b²/2) - exp(-a²/2)) I1, with b=min(a,1)/8,
I0 the integral of f², and I1 the integral of (f')² over [-a,a]. The
coefficient is at most the bracket divided by 2π.
"""

from fractions import Fraction
from math import comb


def integrated_even_power(power, shift):
    """Integrate u^shift (1-u²)^power over the unit interval."""
    return sum(
        Fraction((-1)**k * comb(power, k), 2*k + shift + 1)
        for k in range(power + 1)
    )


def bracket_enclosure(a):
    b = min(a, Fraction(1)) / 8
    i0 = 2 * b * integrated_even_power(6, 0)
    i1 = 72 / b * integrated_even_power(4, 2)
    assert i0 / i1 == Fraction(10, 39) * b**2
    start = b**2 / 2
    end = a**2 / 2
    cut = min(end, Fraction(1, 2))
    # On [start,cut], exp(-t) >= 1-t. The omitted tail contributes >= 0.
    delta_low = (cut - start) * (1 - (cut + start) / 2)
    # On [start,end], exp(-t) <= 1 and its integrated mass is at most 1.
    delta_high = min(end - start, 1)
    assert 0 < delta_low <= delta_high
    return i0 - delta_high * i1, i0 - delta_low * i1


def main():
    bounds = []
    for j in range(1, 257):
        a = Fraction(j, 64)
        low, high = bracket_enclosure(a)
        assert isinstance(low, Fraction) and isinstance(high, Fraction)
        assert low <= high < 0
        bounds.append((high, a))
    upper, half_length = max(bounds)
    print(f"{len(bounds)} negative upper endpoints for a=j/64, j=1..256")
    print(f"Largest certified bracket upper endpoint {upper} at a={half_length}")


if __name__ == "__main__":
    main()
