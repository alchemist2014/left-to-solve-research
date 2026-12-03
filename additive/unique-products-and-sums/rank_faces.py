"""Finite face inheritance and transverse singleton checks using unordered multiset sums."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
import json


def rank(vectors):
    rows = [list(map(Fraction, row)) for row in vectors]
    pivot = 0
    for column in range(len(rows[0]) if rows else 0):
        choice = next((i for i in range(pivot, len(rows)) if rows[i][column]), None)
        if choice is None:
            continue
        rows[pivot], rows[choice] = rows[choice], rows[pivot]
        base = rows[pivot]
        for i in range(pivot + 1, len(rows)):
            if rows[i][column]:
                scale = rows[i][column] / base[column]
                rows[i] = [x - scale*y for x, y in zip(rows[i], base)]
        pivot += 1
    return pivot


def delta(x, a):
    return tuple(j-k for j, k in zip(x, a))


def counts(points, h):
    return Counter(tuple(map(sum, zip(*p))) for p in combinations_with_replacement(points, h))


def check(grid, h):
    dimension = len(grid[0])
    faces_checked = 0
    strict_codimension = Counter()
    for mask in range(1, 1 << len(grid)):
        pts = tuple(p for i, p in enumerate(grid) if mask & (1 << i))
        total = counts(pts, h)
        uniques = sum(v == 1 for v in total.values())
        d = rank([delta(p, pts[0]) for p in pts])
        faces = {pts}
        for normal in product(range(-1, 2), repeat=dimension):
            ht = [sum(x*y for x, y in zip(p, normal)) for p in pts]
            lowest = min(ht)
            faces.add(tuple(p for p, x in zip(pts,ht) if x == lowest))
        for face in faces:
            a = face[0]  # The lexicographic minimum is a vertex of this finite face.
            span = [delta(x, a) for x in face]
            f = rank(span)
            inside = counts(face, h)
            assert all(total[s] == r for s, r in inside.items())
            assert uniques >= sum(v == 1 for v in inside.values()) + d - f
            # Test the stronger independent-direction certificate at the chosen vertex.
            for p in pts:
                s = tuple((h-1)*x+y for x, y in zip(a, p))
                if s not in inside and total[s] == 1:
                    span.append(delta(p, a))
            assert rank(span) == d
            strict_codimension[d-f] += 1
            faces_checked += 1
    return dict(subsets=(1 << len(grid))-1, faces_checked=faces_checked,
                codimension=dict(sorted(strict_codimension.items())))


def main():
    tests = {}
    for side, dim in [(3,2), (2,3)]:
        grid = list(product(range(side), repeat=dim))
        for h in [2,3]:
            tests[f'side_{side}_dimension_{dim}_order_{h}'] = check(grid, h)
    print(json.dumps(tests, indent=2))


if __name__ == '__main__':
    main()
