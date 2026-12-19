"""Finite checks of identities and constructions in orders.tex. No dependencies."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb

if not __debug__:
    raise RuntimeError("Run this checker with Python assertions enabled.")


def binary_counts(bound=1 << 15, hmax=8):
    """Count distinct-summand representations, saturating at two."""
    allowed = [a for a in range(bound) if a.bit_count() <= 2]
    assert len(allowed) == 1 + 15 + comb(15, 2) and bound == 1 << 15
    rows = [bytearray(bound) for _ in range(hmax + 1)]
    rows[0][0] = 1
    for a in allowed:
        for r in range(hmax, 0, -1):
            dst, src = rows[r], rows[r - 1]
            for b in range(bound - a):
                if src[b]:
                    dst[b + a] = min(2, dst[b + a] + src[b])
    for h in range(2, hmax + 1):
        # Check the distinct counts independently on small targets.
        counts = Counter(sum(c) for c in combinations([a for a in allowed if a < 32], h))
        assert all(rows[h][v] == min(2, counts[v]) for v in range(32))
        for v, count in enumerate(rows[h]):
            if v.bit_count() > 2 * h:
                assert count == 0
            if h <= v.bit_count() <= 2 * h:
                assert count == 2
        last = max(v for v, count in enumerate(rows[h])
                   if v.bit_count() <= 2 * h and count < 2)
        print("Binary example", h, "terms, largest target of weight at most twice the order with fewer than two distinct representations below", bound, "is", last)


def split_power(exponents, h):
    """Check the two decompositions used for binary weights below h."""
    j = next(i for i, b in enumerate(exponents)
             if b - (exponents + [0])[i + 1] >= h + 3)
    terms = [1 << b for b in exponents]
    total = sum(terms)
    p = terms.pop(j)
    d = h - len(terms)
    assert 2 <= d <= h
    terms += [p >> e for e in range(1, d - 1)]
    r = p >> (d - 2)
    assert r % 8 == 0
    outputs = set()
    for a in (r // 4, 3 * r // 8):
        row = tuple(sorted(terms + [a, r - a]))
        assert sum(row) == total and len(row) == len(set(row)) == h
        assert all(x.bit_count() in (1, 2) for x in row)
        outputs.add(row)
    assert len(outputs) == 2


def binary_splits():
    n = 0
    for h in range(2, 33):
        for w in range(1, h):
            for j in range(w):
                # Tight isolated gap, consecutive exponents on either side.
                low = list(range(w - j - 1))[::-1]
                top = (low or [0])[0] + h + 3
                exponents = list(range(top, top + j + 1))[::-1] + low
                split_power(exponents, h)
                n += 1
    print("Isolated power splits through 32 terms:", n)


def first_decrease(h):
    """Enumerate all alternative multisets of one separated tuple."""
    b = 256
    q = 1000 * h * h * b
    levels = [q ** e for e in range(h, 0, -1)]
    xs = [3 * t for t in levels]
    gaps = [t // b for t in levels]
    bands = [(g // (2 * h), (2 * h + 1) * t) for g, t in zip(gaps, levels)]
    assert all(g % (2 * h) == 0 for g in gaps)
    marks = {0} | set(xs) | {x + 1 for x in xs}
    for x, y in zip(xs, xs[1:]):
        marks.update([x // 2, x // 2 + y, x // 2 + y - 1, (x + y) // 2])
    for i, x in enumerate(xs):
        assert not any(x - gaps[i] < y < x for y in marks)
        for d in marks:
            if x < d < x + gaps[i]:
                assert not any(lo <= d - x <= hi for lo, hi in bands[i + 1:])
    found, distinct = set(), set()
    alt = 0
    sums = sum(xs)
    samples = 0
    for ds in combinations_with_replacement(sorted(marks, reverse=True), h):
        samples += 1
        if sum(ds) != sums or ds == tuple(xs):
            continue
        alt += 1
        j = next(i for i in range(h) if ds[i] < xs[i])
        found.add(j)
        if len(set(ds)) == h:
            distinct.add(j)
        assert j + 1 < h
        assert all(0 <= ds[i] - xs[i] < gaps[j] // (2 * h) for i in range(j))
        assert 2 * sum(ds[j + 1:]) >= gaps[j]
        for i in range(j + 2):
            lo, hi = bands[min(i, j)]
            assert lo <= ds[i] <= hi
    assert distinct == found == set(range(h - 1))
    assert samples == comb(len(marks) + h - 1, h)
    print("First decrease", h, "terms:", samples, "multisets,", alt, "alternatives")


def sample_checks():
    """All nonempty subfamilies of three independent binary positions.

    A witness uses three independently retained position/value pairs.
    Enumerate all 64 retention outcomes and compare the first and second
    moments with the overlap formula. Positions use the same two values.
    """
    rows = list(product(range(2), repeat=3))
    experiments = pairs = 0
    for mask in range(1, 1 << len(rows)):
        family = [x for i, x in enumerate(rows) if mask >> i & 1]
        f = len(family)
        hits = [sum(all(draw >> (2 * j + a) & 1 for j, a in enumerate(row))
                    for row in family) for draw in range(64)]
        assert sum(hits) == 8 * f
        overlap = Counter(tuple(i for i in range(3) if x[i] == y[i])
                          for x in family for y in family)
        pairs += f * f
        second = sum(z * z for z in hits)
        assert second == sum(k * (1 << len(j)) for j, k in overlap.items())
        upper = 0
        for j in [s for length in (1, 2, 3) for s in combinations(range(3), length)]:
            counts = Counter(tuple(row[i] for i in j) for row in family)
            peak = max(counts.values())
            assert overlap[j] <= f * peak
            upper += f * peak * (1 << len(j))
            for limit in range(1, f + 1):
                common = {u for u, v in counts.items() if v > limit}
                assert len(common) * limit < f
                shift = 4
                grouped = {sum(u) - shift for u in common}
                for row in family:
                    if tuple(row[i] for i in j) in common:
                        rem = sum(row[i] for i in range(3) if i not in j)
                        assert sum(row) - shift - rem in grouped
        assert 0 <= second - f * f <= upper
        experiments += len(hits)
    print("Sampling:", experiments, "retention experiments,", pairs, "ordered witness pairs")


if __name__ == "__main__":
    binary_counts()
    binary_splits()
    for order in range(2, 7):
        first_decrease(order)
    sample_checks()
    print("All checks passed.")
