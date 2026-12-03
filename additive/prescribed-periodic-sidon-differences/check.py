"""Exhaustive small checks of constructive gap compression and dense block insertion."""
from itertools import combinations
from math import comb
import json


def distances(marks):
    return [b - a for a, b in combinations(marks, 2)]


def sidon(marks):
    values = distances(marks)
    return len(set(values)) == len(values)


def positions(gaps, first):
    marks = [first]
    for gap in gaps:
        marks.append(marks[-1] + gap)
    return marks


def compress(marks, modulus, cutoff):
    size = len(marks)
    comparisons = comb(comb(size, 2), 2)
    gaps = [b - a for a, b in zip(marks, marks[1:])]
    first = (marks[0] - 1) % modulus + 1
    for j, original in enumerate(gaps):
        if original <= cutoff:
            continue
        residue = (original - cutoff - 1) % modulus
        for index in range(comparisons + 1):
            gaps[j] = cutoff + 1 + residue + index * modulus
            if sidon(positions(gaps, first)):
                break
        else:
            raise AssertionError("no permissible gap value")
    compressed = positions(gaps, first)
    assert compressed[-1] <= modulus + (size - 1) * (cutoff + modulus * (comparisons + 1))
    assert all(a % modulus == b % modulus for a, b in zip(marks, compressed))
    for a, b in zip(distances(marks), distances(compressed)):
        assert (a == b) if a <= cutoff else (b > cutoff and a % modulus == b % modulus)
    return compressed


def dense_block(old, u, residues, modulus, holes, ruler):
    mask = {(x - y) % modulus for x in residues for y in residues}
    assert all((a - x) % modulus in mask for a in residues for x in old)
    old_differences = set(distances(old))
    assert not (holes & old_differences)
    forbidden = old_differences | holes
    scaled = [modulus * x for x in ruler]
    remove = {b for a, b in combinations(scaled, 2) if b - a in forbidden}
    assert len(remove) <= len(forbidden)
    cutoff = max(old_differences | holes | {1})
    z = scaled[-1] + max(old) + cutoff + 1
    z += (u - z) % modulus
    new = old + [z + x for x in scaled if x not in remove]
    result = distances(new)
    assert len(result) == len(set(result))
    assert all(d in old_differences or (d % modulus in mask and d not in holes)
               for d in result)
    return bool(remove)


def run():
    total_compressions = changed = total_blocks = pruned = 0
    accepted_sets = 0
    for k in range(2, 6):
        for tail in combinations(range(1, 23), k - 1):
            points = (0,) + tail
            if not sidon(points):
                continue
            accepted_sets += 1
            for m in [1, 2, 3, 5]:
                for target_height in [1, 3, 7]:
                    new = compress(points, m, target_height)
                    total_compressions += 1
                    changed += new[-1] - new[0] < points[-1]
    for m in [1, 2, 3, 4, 5]:
        for k in [2, 3, 4]:
            for points in combinations(range(1, 11), k):
                if not sidon(points):
                    continue
                residues = {x % m for x in points}
                holes = {m, 2*m, 4*m} - set(distances(points))
                for u in sorted(residues):
                    pruned += dense_block(list(points), u, residues, m, holes, (0, 1, 4, 14, 16, 21))
                    total_blocks += 1
    residues = {0, 1, 3}
    for u in sorted(residues):
        pruned += dense_block([2, 6], u, residues, 8, {8, 24}, (0, 1, 4, 14, 16, 21))
        total_blocks += 1
    return dict(max_seed_span=22, seed_ranks=[2,3,4,5], unshifted_sidon_seeds=accepted_sets,
                compressions=total_compressions, strictly_shorter=changed,
                dense_block_checks=total_blocks, dense_block_checks_requiring_deletion=pruned)


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
