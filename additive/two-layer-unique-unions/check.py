"""Enumerate two-layer hosts with at most one disjoint decomposition per six-set."""
from itertools import combinations
from math import comb, factorial
import json


def census(rows, columns):
    cells = rows * columns
    boxes = [tuple(row*columns+col for row in (a,b) for col in (i,j))
             for a,b in combinations(range(rows),2) for i,j in combinations(range(columns),2)]
    masks = [[sum(((layer>>pos)&1)<<k for k,pos in enumerate(box)) for box in boxes]
             for layer in range(1 << cells)]
    opposite = [sum(((m>>k)&1)<<(3-k) for k in range(4)) for m in range(16)]
    best, ties = 0, 0
    for layer, values in enumerate(masks):
        for other in range(layer+1):
            size = layer.bit_count()+other.bit_count()
            if size < best:
                continue
            if any((value & opposite[ref]).bit_count()>1
                   for value,ref in zip(values,masks[other])):
                continue
            if size > best:
                best, ties = size, 0
            ties += 1 if layer==other else 2
    assert best == cells+1
    if min(rows,columns)>=3:
        matchings = sum(comb(rows-1,k)*comb(columns-1,k)*factorial(k)
                        for k in range(min(rows,columns)))
        assert ties == 2*cells*matchings
    elif rows == 2 and columns >= 3:
        assert ties == 4*columns*(2**(columns-1)+(columns-1)*2**(columns-2))
    else:
        assert ties == 32
    return dict(rows=rows,columns=columns,labelled_arrays=4**cells,
                maximum_edges=best,labelled_extremizers=ties)


if __name__ == '__main__':
    print(json.dumps([census(*dims) for dims in [(2,2),(2,3),(2,4),(3,3)]],indent=2))
