"""Physical-cell exhaustive checks for the sharp two-layer extremum."""
from itertools import combinations, product
import json


def rectangles(rows, cols):
    for r, s in combinations(range(rows), 2):
        for i, j in combinations(range(cols), 2):
            yield (r*cols+i, s*cols+j, r*cols+j, s*cols+i)


def valid(upper, lower, boxes, require_even):
    for p, q, r, s in boxes:
        count = sum(((upper >> i) & 1) * ((lower >> j) & 1)
                    for i, j in ((p,q), (q,p), (r,s), (s,r)))
        if count > 2 or (require_even and count == 1):
            return False
    return True


def exhaustive(rows, cols, require_even):
    boxes = list(rectangles(rows, cols))
    best = 0
    ties = 0
    # Sorting layers covers every array up to interchange of the two layers.
    layers = range(1 << (rows*cols))
    for first in layers:
        for second in range(first+1):
            if not valid(first, second, boxes, require_even):
                continue
            edges = first.bit_count() + second.bit_count()
            if edges > best:
                best, ties = edges, 0
            ties += edges == best
    assert best == rows*cols + rows + cols - 2
    return dict(rows=rows, columns=cols, require_even=require_even, layer_pairs=len(layers)*(len(layers)+1)//2,
                maximum=best, maximizing_pairs=ties)


def construction(rows, cols):
    full = (1 << (rows*cols))-1
    cut = sum(1 << (r*cols+c) for r,c in product(range(rows),range(cols))
              if (r == rows-1) != (c == cols-1))
    assert cut.bit_count() == rows + cols - 2
    assert valid(full, cut, rectangles(rows, cols), True)


if __name__ == '__main__':
    complete = [exhaustive(m, n, even) for m, n in [(2,2), (2,3), (2,4), (3,3)]
                for even in (False, True)]
    for rows, cols in product(range(2,13), repeat=2):
        construction(rows, cols)
    print(json.dumps(dict(exhaustive=complete, construction_dimensions=121),indent=2))
