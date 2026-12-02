"""Audit the finite compression by exact row reduction on small inputs.

Based on the independent reviewer's verifier. The normalized set always contains 0.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
import json


@lru_cache(None)
def solve(equations, size):
    rows = [list(row) for row in equations]
    pivots = []
    for column in range(size):
        i = len(pivots)
        pivot = next((j for j in range(i, len(rows)) if rows[j][column]), None)
        if pivot is None:
            continue
        rows[i], rows[pivot] = rows[pivot], rows[i]
        scale = rows[i][column]
        rows[i] = [Fraction(x, scale) for x in rows[i]]
        for j, row in enumerate(rows):
            if j != i and row[column]:
                rows[j] = [x-row[column]*y for x, y in zip(row, rows[i])]
        pivots.append(column)
    assert all(row[-1] == 0 for row in rows[len(pivots):])
    answer = [0]*size
    for column, row in zip(pivots, rows):
        answer[column] = row[-1]
    return answer


def check(marks, distance):
    n = len(marks)
    sums = {a+b for a, b in combinations_with_replacement(marks, 2)}
    starts = sorted(s for s in sums if s-distance not in sums)
    coords = {}
    for i, start in enumerate(starts):
        t = 0
        while start+t*distance in sums:
            coords[start+t*distance] = i, t
            t += 1
    equations = set()
    for a, b in combinations_with_replacement(marks, 2):
        i, t = coords[a]
        j, u = coords[b]
        k, v = coords[a+b]
        row = [0]*len(starts)
        row[i] += 1
        row[j] += 1
        row[k] -= 1
        equations.add(tuple(row+[v-t-u]))
    positions = solve(tuple(sorted(equations)), len(starts))

    def image(s):
        i, t = coords[s]
        return positions[i]+t

    target = Counter()
    actual = Counter()
    for s in sums:
        target[image(s)] += 2
    for a in marks:
        for b in marks:
            z = image(a)+image(b)
            assert z == image(a+b)
            actual[z] += 1
    error = sum(abs(actual[z]-target[z]) for z in actual.keys() | target.keys())
    assert error <= n + 2*(n*(n+1)//2-len(sums))


if __name__ == '__main__':
    count = 0
    for n in range(2, 8):
        for rest in combinations(range(1, 8), n-1):
            for d in range(1, 12):
                check((0, *rest), d)
                count += 1
    print(json.dumps(dict(diameter_at_most=7, cardinality=[2, 7], shifts=[1, 11],
                          set_and_shift_pairs=count), indent=2))
