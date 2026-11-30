"""Verify the chance-accuracy witness that the honest histogram alone can decode."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb


def chance_atoms(d, h, k, code):
    """Generate honest histograms and their conditional probabilities at a fixed code."""
    if (d, h) == (4, 4):
        a, b = list(combinations(range(4), 2))[code]
        for sign in (-1, 1):
            counts = [1] * 4
            counts[a] += sign
            counts[b] -= sign
            yield tuple(counts), Fraction(1, 2)
        return

    others = [label for label in range(d) if label != code]
    high = Fraction(h, d * (h - 2))
    for a, b in combinations(others, 2):
        counts = [0] * d
        counts[code] = h - 2
        counts[a] = counts[b] = 1
        yield tuple(counts), high / comb(d - 1, 2)

    if d == 3:
        smaller = next(i for i in range(1, h // 2 + 1) if i != k)
        for a, b in (others, reversed(others)):
            counts = [0] * d
            counts[a], counts[b] = smaller, h - smaller
            yield tuple(counts), (1 - high) / 2
    else:
        floor, remainder = divmod(h, d - 1)
        for larger in combinations(others, remainder):
            counts = [floor] * d
            counts[code] = 0
            for label in larger:
                counts[label] += 1
            yield tuple(counts), (1 - high) / comb(d - 1, remainder)


def check_panel(d, h, k):
    decoder = {}
    observed_by_code = []
    for code in range(d):
        observed = Counter()
        means = [Fraction(0)] * d
        for honest, mass in chance_atoms(d, h, k, code):
            assert mass > 0 and len(honest) == d and min(honest) >= 0
            assert sum(honest) == h
            shape = sorted(n for n in honest if n)
            assert shape not in ([h], [k, h - k])
            assert decoder.setdefault(honest, code) == code
            for i, count in enumerate(honest):
                means[i] += mass * count
            # All arbitrary reporters use label zero at the chance endpoint.
            combined = (honest[0] + k,) + honest[1:]
            observed[combined] += mass
        assert sum(observed.values()) == 1
        # Uniformly shuffling honest positions converts these means to marginals.
        assert means == [Fraction(h, d)] * d
        observed_by_code.append(observed)

    reference = None
    for state in range(d):
        averaged = Counter()
        for offset in range(d):
            code = (state + offset) % d
            assert (code - offset) % d == state
            for counts, mass in observed_by_code[code].items():
                averaged[counts] += mass / d
        assert sum(averaged.values()) == 1
        if reference is None:
            reference = averaged
        assert averaged == reference
    return len(decoder)


if __name__ == "__main__":
    panels = 0
    supports = 0
    for h in range(4, 13):
        for d in range(3, min(h + 1, 9) + 1):
            max_k = min((h - 1) // 2, h // (d - 1))
            for k in range(1, max_k + 1):
                supports += check_panel(d, h, k)
                panels += 1
    print(f"Verified {panels} admissible panels, {supports} distinct panel/histogram pairs.")
    print("Checked exact marginals, histogram decoding, endpoint separation and "
          "state-independent observations after offset averaging.")
