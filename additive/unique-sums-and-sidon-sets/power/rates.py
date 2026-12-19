"""Check the numerical rates for the mixed binary and quaternary construction.

Python 3.10+, standard library only. No floating-point logarithms or roots.
One block clears every rate denominator. Strict inequalities on this block
remain strict on its positive multiples, giving exponential slack for fixed
constant factors. These checks do not test the combinatorial arguments.
"""

from fractions import Fraction


if not __debug__:
    raise SystemExit("Run with Python optimizations disabled.")


def check(condition: bool, description: str) -> None:
    if not condition:
        raise ArithmeticError(description)
    print(f"PASS  {description}")


def main() -> None:
    q = 13
    D = 20_000
    half = D // 2
    b = 153            # log2 of the number of rows
    a = 68_510         # log2 of the expected number of selected words
    t = 11_528         # ordinary row distance threshold
    s = 18_516         # weighted row distance threshold
    z = Fraction(805, 1000)
    y = Fraction(87, 100)
    H = q ** (3 * half)  # number of words before random selection

    check(D == 2 * half and 0 < b < a and 2**a < H, "block and sampling sizes")
    check(D < 2 * t < 2 * D and 3 * half < 2 * s < 6 * half, "distance thresholds")
    check(1 < q * z < q and 1 < q * y < q, "both moment powers exceed one")

    # Each nonzero binary message gives a uniform random row. The ordinary
    # weight of a quaternary discrepancy is 1, its weighted cost is 2.
    for base, power, threshold, label in (
        (z, 1, t, "ordinary row moment"),
        (y, 2, s, "weighted row moment"),
    ):
        factor = (1 + base) * (1 + 3 * base**power) / 8
        check(2**b * factor**half < base**threshold, label)

    # The row difference, independent of its starting row, fixes the
    # projection to test. Sum counting also pays for the starting row.
    check(2**b * H < 2**a * q**t, "same-word sum count")
    check(2**a < q**s, "forbidden word projections")

    # Write u = q^(-1/3). The following rational upper bound on u also
    # gives a lower bound on each local alphabet size to the power 1/3.
    upper = Fraction(4253, 10_000)
    check(upper > 0 and q * upper**3 > 1, "reciprocal cube root bound")
    factors = (Fraction(2), Fraction(q + 1, q))
    for width, factor in enumerate(factors, start=1):
        h = q**width
        # Local counts when one unordered pair occurs in both orders.
        check(h**2 + h * (q - 1) <= factor * h**2,
              f"four words, equal endpoint rows, width {width}")
        check(h + 2**width * h * (q - 1) <= factor * h**2,
              f"four words, differing endpoint rows, width {width}")

        # Compare h^(-4/3) + 4^(2*width/3) h^(-1/3) with 1 + h^(-1/3).
        # Multiply by h^(1/3), move 1/h to the right, then cube.
        lower = upper ** (-width) + 1 - Fraction(1, h)
        check(lower > 0 and 4 ** (2 * width) < lower**3,
              f"six-word interpolation at differing rows, width {width}")

    # Divide each deletion estimate by the expected size 2^a. For four
    # words the quotient is 2^(3a+3b) times the local factors divided by H^2.
    check(2 ** (3 * a + 3 * b) * (factors[0] * factors[1])**half < H**2,
          "four-word deletion rate")

    # For six words the two costs have weights 1/3 and 2/3. Cube the
    # quotient and bound the product over supports using u < upper.
    local = (1 + upper) * (1 + upper**2)
    check(2 ** (11 * a + 6 * b) * local ** (3 * half) < H**7,
          "six-word deletion rate")

    saving = Fraction(b, a + b)
    check(saving == Fraction(153, 68_663) and saving > Fraction(1, 450),
          "exponent saving 153/68663 exceeds 1/450")


if __name__ == "__main__":
    main()
