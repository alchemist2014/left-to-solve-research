"""Finite window test and exact divisibility controls for the two-prime argument."""
from itertools import product
from math import gcd
from collections import Counter
import json


def windows(r, s):
    cells = set(product(range(r + 1), range(s + 1)))
    boxes = [{(i + x, j + y) for i in range(r) for j in range(s)}
             for x, y in product(range(2), repeat=2)]
    assert set.union(*boxes) == cells
    out = Counter()

    def visit(marks):
        for box in boxes:
            if len(box & marks) > 1:
                return
        for box in boxes:
            if not (box & marks):
                for cell in box:
                    visit(marks | {cell})
                return
        out['windows'] += 1
        X = lambda i, j: sum((i, j + v) in marks for v in range(s))
        Y = lambda i, j: sum((i + u, j) in marks for u in range(r))
        assert X(0, 0) == X(r, 0) and X(0, 1) == X(r, 1)
        assert Y(0, 0) == Y(0, s) and Y(1, 0) == Y(1, s)
        dx, dy = X(0, 0) - X(0, 1), Y(0, 0) - Y(1, 0)
        assert dx == int((0, 0) in marks) - int((0, s) in marks)
        assert dy == int((0, 0) in marks) - int((r, 0) in marks)
        assert not (dx and dy)
        out['change_X'] += bool(dx)
        out['change_Y'] += bool(dy)
    visit(set())
    return dict(r=r, s=s, **out)


def masks():
    cnt = Counter()
    for r, s, a, b in product(range(2, 7), range(2, 7), range(1, 21), range(1, 21)):
        cnt['tested'] += 1
        A, B = a // gcd(a, b), b // gcd(a, b)
        vals = [A*i + B*j for i in range(r) for j in range(s)]
        if B % r == 0:
            step, period = r, B*s
        elif A % s == 0:
            step, period = s, A*r
        else:
            cnt['excluded_by_divisibility'] += 1
            if len(set(vals)) < r*s:
                cnt['with_repetitions'] += 1
            continue
        cnt['explicit_tilings'] += 1
        translates = range(0, period // (s if step == r and B % r == 0 else r), step)
        arr = [(x + t) % period for x in vals for t in translates]
        assert sorted(arr) == list(range(period))
    return dict(cnt)


def meetings():
    counts = Counter()
    for r, s in product(range(2, 5), repeat=2):
        for a, b, c, d in product(range(1, 10), repeat=4):
            if a*d <= b*c:
                continue
            if b % (r*gcd(a, b)) == 0 or c % (s*gcd(c, d)) == 0:
                continue
            counts['meetings'] += 1
            k, l = r*s*(b+d), r*s*(a+c)
            t = r*s*(a*d-b*c)
            assert k % r == l % s == 0 and t > 0
            assert (k*a, k*c + t) == (l*b + t, l*d)
            if a % (s*gcd(a, b)) == 0 and d % (r*gcd(c, d)) == 0:
                counts['both_single_masks_pass'] += 1
    assert {2*i+j for i,j in product(range(2),repeat=2)} == {i+2*j for i,j in product(range(2),repeat=2)} == set(range(4))
    return dict(counts)


rows = [windows(r, s) for r, s in product(range(2, 7), repeat=2)]
print(json.dumps(dict(windows=rows, total_windows=sum(r['windows'] for r in rows),
                      masks=masks(), shared=meetings()), indent=2))
