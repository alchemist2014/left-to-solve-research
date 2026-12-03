"""Independent full-rank minors and direct diameter-40 count of listed affine types."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import csv
import json
import math

base = Path(__file__).resolve().parent
table = json.loads((base/'classify.json').read_text())['rigid_types_size_at_least_four']
width = 40


def det(matrix):
    rows = [[Fraction(v) for v in row] for row in matrix]
    value = Fraction(1)
    for i in range(len(rows)):
        pivot = next((j for j in range(i,len(rows)) if rows[j][i]), None)
        if pivot is None:
            return 0
        if i != pivot:
            rows[i], rows[pivot] = rows[pivot], rows[i]
            value = -value
        value *= rows[i][i]
        for j in range(i+1,len(rows)):
            coefficient = rows[j][i] / rows[i][i]
            rows[j] = [u - coefficient*v for u,v in zip(rows[j],rows[i])]
    assert value.denominator == 1
    return int(value)


results = []
counts = Counter({(1,1):1,(3,2):width,(4,3):width//2,
                  (6,3):math.comb(width,2)-width//2})
for count, sets in table.items():
    for marks in sets:
        n = len(marks)
        groups = {}
        for a,b in combinations_with_replacement(range(n),2):
            groups.setdefault(marks[a]+marks[b],[]).append((a,b))
        assert max(map(len,groups.values())) == 2
        assert sum(len(block)==1 for block in groups.values()) == int(count)
        rows = []
        for terms in groups.values():
            if len(terms)==2:
                left,right = terms
                rows.append([left.count(j)-right.count(j) for j in range(2,n)])
        for selection in combinations(range(len(rows)),n-2):
            minor = det([rows[j] for j in selection])
            if minor:
                break
        else:
            raise ArithmeticError(f'no rank certificate for {marks}')
        D = marks[-1]
        reflected = [D-x for x in reversed(marks)]
        copies = (1 if marks==reflected else 2)*(width//D)
        counts[int(count),n] += copies
        results.append(dict(marks=marks,rows_of_minor=selection,determinant=minor,
                            direct_affine_copies=copies))
with (base/'diameter40.csv').open() as file:
    direct = {(int(row['singletons']),int(row['marks'])):int(row['normalized_sets'])
              for row in csv.DictReader(file)}
assert dict(counts)==direct
print(json.dumps({'certificates':results,'integer_cases_reconciled':sum(direct.values())},indent=2))
