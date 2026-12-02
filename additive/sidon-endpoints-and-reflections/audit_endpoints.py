"""Verify small marked Sidon sets via ordered differences and clipped gaps."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
import json


def minimum(old_value, new_value):
    return new_value if old_value is None else min(old_value, new_value)


def examine(parent, modulus, totals):
    size = len(parent)
    cutoff = next(k for k in range(1, size + 1) if k**4 >= size**3)
    scales = []
    width = size
    while 2 * width <= cutoff * (cutoff - 1):
        scales.append(width)
        width *= 2

    densities = []
    anchor_minima = []
    endpoint_minima = {}
    for anchor in parent:
        if modulus:
            offsets = sorted((x - anchor) % modulus for x in parent)
        else:
            offsets = [x - anchor for x in parent if x >= anchor]
        counts = [sum(x < 2 * width for x in offsets) for width in scales]
        density = sum((Fraction(size * (r + 1), width)
                       for width, r in zip(scales, counts)), Fraction()) / max(1, len(scales))
        densities.append(density)
        least_energy = None
        for mask in range(1, 1 << (len(offsets) - 1)):
            subset = [0] + [x for bit, x in enumerate(offsets[1:]) if mask >> bit & 1]
            sums = sorted({x + y for x in subset for y in subset})
            count = comb(len(subset) + 1, 2)
            assert len(sums) == count
            gaps = list(zip(sums, sums[1:]))
            unscaled_energy = sum((v - u)**2 for u, v in gaps)
            energy = Fraction(unscaled_energy, count)
            least_energy = minimum(least_energy, energy)
            if modulus is None:
                key = (anchor, anchor + subset[-1])
                endpoint_minima[key] = minimum(endpoint_minima.get(key), energy)
            if len(subset) >= cutoff:
                shell_energy = 0
                for width, num_marks in zip(scales, counts):
                    pieces = [min(v, 2 * width) - max(u, width) for u, v in gaps
                              if min(v, 2 * width) > max(u, width)]
                    assert sum(pieces) == width
                    assert len(pieces) <= comb(num_marks + 1, 2) + 1
                    assert 2 * len(pieces) <= (num_marks + 1)**2
                    mass = sum(length**2 for length in pieces)
                    assert mass * len(pieces) >= width**2
                    shell_energy += mass
                    totals['clipped shells'] += 1
                assert shell_energy <= unscaled_energy
                if scales:
                    assert unscaled_energy * density**2 >= 2 * size**2 * len(scales)
            totals['subsets'] += 1
        if least_energy is not None:
            anchor_minima.append(least_energy)
    if scales:
        assert sum(densities) <= size * (2 + Fraction(4, len(scales)))
        totals['parents with scales'] += 1
    for rank, energy in enumerate(sorted(anchor_minima), 1):
        assert Fraction(rank**2 * len(scales), 64 * size**2) <= energy
    for rank, energy in enumerate(sorted(endpoint_minima.values()), 1):
        assert Fraction(rank * len(scales), 64 * size**2) <= energy
    totals['parents'] += 1


def main():
    totals = Counter()
    for modulus, span in [(None, 19), (11, 11), (13, 13), (16, 16), (19, 19), (21, 21)]:
        for size in range(2, 8):
            if size * (size - 1) > (span - 1) * (1 if modulus else 2):
                continue
            for rest in combinations(range(1, span), size - 1):
                parent = (0,) + rest
                differences = [x - y for x in parent for y in parent if x != y]
                if modulus:
                    differences = [x % modulus for x in differences]
                if len(differences) == len(set(differences)):
                    examine(parent, modulus, totals)
    print(json.dumps(totals, sort_keys=True))


if __name__ == '__main__':
    main()
