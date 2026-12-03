"""Exact finite check of the normalized universal Freiman construction."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
import json
from math import lcm


def normalized_equations(values):
    dimension = len(values) - 1
    by_sum = {}
    equations = []
    for i, j in combinations_with_replacement(range(len(values)), 2):
        total = values[i] + values[j]
        exponent = [0] * dimension
        if i:
            exponent[i - 1] += 1
        if j:
            exponent[j - 1] += 1
        if total in by_sum:
            row = [a - b for a, b in zip(exponent, by_sum[total])]
            equations.append(row)
        else:
            by_sum[total] = exponent
    return equations


def rational_kernel(rows, columns):
    matrix = [[Fraction(a) for a in row] for row in rows]
    pivots = []
    for col in range(columns):
        pivot = next((r for r in range(len(pivots), len(matrix)) if matrix[r][col]), None)
        if pivot is None:
            continue
        i = len(pivots)
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        matrix[i] = [v / matrix[i][col] for v in matrix[i]]
        for j, row in enumerate(matrix):
            if j != i and row[col]:
                matrix[j] = [a - row[col] * b for a, b in zip(row, matrix[i])]
        pivots.append(col)
    basis = []
    for free in sorted(set(range(columns)) - set(pivots)):
        vec = [Fraction(0)] * columns
        vec[free] = 1
        for i, col in enumerate(pivots):
            vec[col] = -matrix[i][free]
        common = lcm(*(v.denominator for v in vec))
        basis.append([int(common * v) for v in vec])
    return basis


def mod2_rank(rows):
    echelon = {}
    for row in rows:
        coeff = sum((a % 2) << i for i, a in enumerate(row))
        while coeff and coeff.bit_length() in echelon:
            coeff ^= echelon[coeff.bit_length()]
        if coeff:
            echelon[coeff.bit_length()] = coeff
    return len(echelon)


def examine(A):
    m = len(A)-1
    rows = normalized_equations(A)
    basis = rational_kernel(rows, m)
    d = len(basis)
    coord = A[1:]
    if m:
        # All kernel rows are independent. Replacing a chosen row by the
        # physical evaluation preserves rank precisely when it was needed.
        rest = [v for v in basis if len(rational_kernel(
            [coord] + [w for w in basis if w != v], m)) == m-d]
        assert rest
        removed = rest[0]
        axes = [coord]
        for v in basis:
            if v != removed:
                C = max(0, max((-y)//x+1 for x,y in zip(coord,v)))
                axes.append([y+C*x for x,y in zip(coord,v)])
        assert all(v > 0 for row in axes for v in row)
    else:
        axes = []
    pts = [tuple([0]*d)] + list(zip(*axes))
    assert len(pts)==len(A)
    physical = Counter(x+y for x,y in combinations_with_replacement(A,2))
    modeled = Counter(tuple(a+b for a,b in zip(u,v))
                      for u,v in combinations_with_replacement(pts,2))
    projected = {(w[0] if w else 0):ct for w,ct in modeled.items()}
    assert len(modeled)==len(projected) and projected==physical
    E = {a for a in A if a and physical[a]==1}
    present = {0}
    for i,x in enumerate(A[1:],1):
        if x not in E:
            u,v=next((u,v) for u,v in combinations_with_replacement(range(1,i),2)
                     if A[u]+A[v]==x)
            assert all(a+b==c for a,b,c in zip(pts[u],pts[v],pts[i]))
            assert A[u] in present and A[v] in present
        present.add(x)
    assert d<=len(E)
    return d<=1 and m>0, max(physical.values())<=2, m-d-mod2_rank(rows)


def main():
    checked=rank_one=cap_two=0
    torsion_by_size=Counter()
    first_torsion=None
    for bits in product((0,1),repeat=11):
        vals=[0]+[i for i,b in enumerate(bits,1) if b]
        rank1,cap,extra=examine(vals)
        checked+=1
        rank_one+=rank1
        cap_two+=cap
        if extra:
            torsion_by_size[len(vals)]+=1
            if first_torsion is None:first_torsion=vals
    example=[0,3,14,19,25,27,35,37,44,47]
    single,cap,extra=examine(example)
    assert single and cap and extra==1
    rows=normalized_equations(example)
    assert len(rows)==9 and all(row[example.index(14)-1]%2==0 for row in rows)
    return dict(subsets_containing_zero=checked, rank_one_nontrivial=rank_one,
                pair_cap_two=cap_two, two_torsion_examples_by_size=dict(torsion_by_size),
                first_example_in_small_box=first_torsion, torsion_witness=example,
                witness_integer_row_rank=len(example)-2, witness_mod2_row_rank=mod2_rank(rows),
                witness_extra_mod2_map="indicator of 14")

if __name__=='__main__':
    print(json.dumps(main(),indent=2))
