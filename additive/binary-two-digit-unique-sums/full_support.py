"""Compare pair enumeration with reverse binary carries."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
import json


def count_by_splitting(n):
    binary = tuple(i for i in range(n.bit_length()) if (n >> i) & 1)
    frontier = {binary} if 0 < len(binary) <= 4 else set()
    pairs = set()
    while frontier:
        children = set()
        for tokens in frontier:
            for size in (1, 2):
                for indexes in combinations(range(len(tokens)), size):
                    left = tuple(tokens[i] for i in indexes)
                    right = tuple(e for i, e in enumerate(tokens) if i not in indexes)
                    if not 1 <= len(right) <= 2:
                        continue
                    if len(set(left)) == len(left) and len(set(right)) == len(right):
                        pair = tuple(sorted(sum(1 << e for e in side) for side in (left, right)))
                        pairs.add(pair)
            if len(tokens) < 4:
                for i, exponent in enumerate(tokens):
                    if exponent:
                        children.add(tuple(sorted(tokens[:i] + tokens[i + 1:] + (exponent - 1,) * 2)))
        frontier = children
    return len(pairs)


def main():
    limit = 2**15
    marks = [i for i in range(1, limit + 1) if i.bit_count() <= 2]
    counts = Counter(a + b for a, b in combinations_with_replacement(marks, 2) if a + b <= limit)
    for n in range(limit + 1):
        assert counts[n] == count_by_splitting(n)
    singles = sorted(n for n, r in counts.items() if r == 1)
    assert max(counts.values()) == counts[42] == 6 and singles == [2, 3]
    print(json.dumps(dict(maximum_n=limit, marks=len(marks), unordered_maximum=6,
                          witness_at_42=counts[42], singleton_sums=singles,
                          multiplicity_histogram=sorted(Counter(counts[n] for n in range(limit+1)).items())), indent=2))


if __name__ == "__main__":
    main()
