"""Enumerate unordered integer sums without using the predicted block counts."""
from itertools import combinations, combinations_with_replacement
from math import lcm
import json


def slopes(q):
    values = [1]
    while len(values) < q:
        common = lcm(*values)
        values = [common] + [common + value for value in values]
    return values


def make_set(q, m, r):
    values = slopes(q)
    steps = [(m + r + 1) * a + 1 for a in values]
    separation = 2 * (m * max(steps) + r) + 2
    edge = r * max(b // (b-a) for a, b in combinations(values, 2))
    marks = set()
    for i, step in enumerate(steps):
        start = separation * 3**i
        for k in range(m):
            shifts = r if k < edge or k >= m-edge else 1
            marks.update(start + k*step + t for t in range(shifts))
    return sorted(marks)


def statistics(marks):
    sums = {a+b for a, b in combinations_with_replacement(marks, 2)}
    starts = {s for s in sums if s-1 not in sums}
    lengths = []
    for s in starts:
        end = s+1
        while end in sums:
            end += 1
        lengths.append(end-s)
    assert sum(lengths) == len(sums)
    return len(sums), len(starts), min(lengths)


def main():
    exact = []
    thickened = []
    for q in range(2, 8):
        values = slopes(q)
        for m in (2, 3, 8, 21, 64):
            marks = make_set(q, m, 1)
            count, blocks, _ = statistics(marks)
            expected = q * (2*m-1)
            for a, b in combinations(values, 2):
                assert a % (b-a) == b % (b-a) == 0
                u, v = a // (b-a), b // (b-a)
                expected += m*m - max(m-v, 0)*max(m-u, 0)
            assert count == q*(q-1)//2*m*m + q*(2*m-1)
            assert blocks == expected
            exact.append(dict(q=q, m=m, n=len(marks), sums=count, starts=blocks))
    for q in range(2, 6):
        for m in (7, 23, 64, 96):
            for r in (2, 3, 4):
                marks = make_set(q, m, r)
                count, blocks, shortest = statistics(marks)
                assert shortest >= r
                thickened.append(dict(q=q, m=m, r=r, n=len(marks), sums=count,
                                       starts=blocks, shortest_run=shortest))
    return dict(exact_examples=exact, thickened_examples=thickened)


if __name__ == '__main__':
    print(json.dumps(main(), indent=2))
