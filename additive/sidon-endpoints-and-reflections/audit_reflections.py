from collections import Counter
from itertools import accumulate, combinations, product

totals = Counter()


def check(marks):
    n = len(marks)
    diameter = max(marks) - min(marks)
    sums = {a + b for a in marks for b in marks}
    deficit = n * (n + 1) // 2 - len(sums)
    cores = {
        s: sum(1 << i for i, a in enumerate(marks) if s - a in marks)
        for s in sums
    }
    ordered = {s: core.bit_count() for s, core in cores.items()}
    unordered = {
        s: (count + int(s % 2 == 0 and s // 2 in marks)) // 2
        for s, count in ordered.items()
    }
    g = max(unordered.values())
    differences = Counter(a - b for a in marks for b in marks)
    max_diff = max((count for d, count in differences.items() if d), default=0)
    energy = sum(count**2 for count in ordered.values())
    assert energy == sum(count**2 for count in differences.values())
    assert 2 * g <= max(ordered.values()) + 1
    for s, t in combinations(sums, 2):
        assert (cores[s] & cores[t]).bit_count() <= differences[s-t]
        totals['core_pairs'] += 1

    if diameter <= 25:
        steps = range(1, 2*diameter + 2)
    else:
        steps = {s - t for s in sums for t in sums if s > t}
        steps.add(2*diameter + 1)
    for k in range(1, g + 2):
        square = (2*k - 1)**2
        denominator = square - n*max_diff
        if denominator <= 0:
            continue
        upper = (2*n*n - n + 4*(k-1)*deficit)*denominator + 2*g*n*square
        assert energy*denominator <= upper
        for d in steps:
            blocks = sum(s + d not in sums for s in sums)
            penalty = (n - differences[d])**2
            lower = (4*len(sums) + penalty - 4*n)*denominator - upper
            assert 4*blocks*denominator >= lower
            totals['finite_combined_checks'] += 1
    totals['sets'] += 1


for length in range(7):
    for gaps in product(range(1, 5), repeat=length):
        check(tuple(accumulate((0, *gaps))))
for m in range(1, 9):
    check(tuple(sorted(sign * 5**j for j in range(m) for sign in (-1, 1))))
import json
print(json.dumps(totals, sort_keys=True))
