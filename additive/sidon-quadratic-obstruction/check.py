"""Exact checks of the Fourier identities for symmetric integer sets."""
from collections import Counter
from itertools import combinations_with_replacement
import json


def check(centered_marks, steps):
    marks = sorted(centered_marks)
    n = len(marks)
    assert set(marks) == {-a for a in marks}
    positive = [a for a in marks if a > 0]
    unordered = Counter(a + b for a, b in combinations_with_replacement(marks, 2))
    ordered = Counter(a + b for a in marks for b in marks)
    support = set(ordered)
    deficit = n * (n + 1) // 2 - len(support)
    collision = sum(v * (v - 1) for s, v in unordered.items() if s != 0)
    m = len(positive)
    assert ordered[0] == n
    residual = {s: h - 2 - (n if s == 0 else 0) for s, h in ordered.items()}
    assert sum(x * x for x in residual.values()) <= 4 + 8 * collision + 2 * n
    for s, h in ordered.items():
        if s != 0:
            assert h == sum(a + s in centered_marks for a in marks)
            assert h * (h - 1) // 2 <= deficit
    positive_pairs = Counter(a + b for a in positive for b in positive)
    energy = sum(v * v for v in positive_pairs.values())
    assert energy <= 2 * m * m - m + 4 * collision
    triples = sum(positive_pairs[c - a] for c in positive for a in positive)
    # i H(F) has coefficient +1 above zero and -1 below. Squaring
    # removes i up to sign, and Parseval gives its fourth moment.
    sine_square = Counter()
    for a in marks:
        for b in marks:
            if a and b:
                sine_square[a + b] += 1 if a * b > 0 else -1
    sine_fourth = sum(value * value for value in sine_square.values())
    assert sine_fourth == 6 * energy - 8 * triples
    assert sine_fourth <= 3 * n * n + 24 * collision
    steps = tuple(steps)
    for d in steps:
        shifted = {s + d for s in support}
        starts = sum(s - d not in support for s in support)
        assert len(support ^ shifted) == 2 * starts
        # Weighted Fourier residual bound in squared form, via
        # ||2 delta W + delta T||^2 <= 8||delta W||^2 + 2||delta T||^2.
        coefficients = {s: v - (n if s == 0 else 0) for s, v in ordered.items()}
        weighted = sum((coefficients.get(s, 0) - coefficients.get(s-d, 0))**2
                       for s in support | shifted)
        residual_energy = sum(x*x for x in residual.values())
        assert weighted <= 16*starts + 8*residual_energy
    return len(steps)


def main():
    count = cases = sparse_count = sparse_cases = 0
    for mask in range(1, 1 << 10):
        positive = {j for j in range(1, 11) if mask & (1 << (j - 1))}
        for center in (set(), {0}):
            marks = positive | {-j for j in positive} | center
            cases += check(marks, range(1, 4 * max(positive) + 2))
            count += 1
    for base in (3, 5, 7):
        for m in range(2, 13):
            positive = {base**i for i in range(m)}
            for center in (set(), {0}):
                marks = positive | {-j for j in positive} | center
                sparse_cases += check(marks, sorted({1, 2, base, 2 * max(positive),
                                                     4 * max(positive) + 1}))
                sparse_count += 1
    print(json.dumps(dict(symmetric_parents_in_radius_10=count, bounded_shift_cases=cases,
                          geometric_parents=sparse_count, geometric_shift_cases=sparse_cases,
                          identities="signed fourth moment, ordered difference, positive energy, weighted Fourier residual and shifted support"), indent=2))


if __name__ == "__main__":
    main()
