"""Finite controls for the strict dyadic bound. Python 3.10+.

Test binary cyclic polynomials through order 16. Check the equality case
of the pair-row determinant through rank four by direct integer minors.
These tests do not model the valuation specialization or the infinite set.
"""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement


def require(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def polynomial_test(q):
    h = q // 2
    lower = (1 << h) - 1
    expansions = [1]
    for _ in range(1, q):
        power = expansions[-1]
        expansions.append(power ^ (power << 1))
    sparse = deep = 0
    for mask in range(1, 1 << q):
        # Expand at t = 1 + u directly, then read the first nonzero power.
        value = 0
        for r, expansion in enumerate(expansions):
            if mask & (1 << r):
                value ^= expansion
        order = (value & -value).bit_length() - 1
        left, right = mask & lower, mask >> h
        if not left & right:
            require(order < h, q, mask, order)
            sparse += 1
        if (left & right).bit_count() == 1:
            require(order <= h, q, mask, "one opposite pair")
        if order > h:
            require(left == right and left.bit_count() % 2 == 0, q, mask)
            deep += 1
    require(sparse == 3**h - 1 and deep == 2**(h-1) - 1, q, sparse, deep)
    return sparse, deep


def pair_rows(n):
    # Discard signs and duplicates. Include pairs sharing an endpoint.
    sums = [tuple(pair.count(i) for i in range(1, n+1))
            for pair in combinations_with_replacement(range(n+1), 2)]
    rows = set()
    for a, b in combinations(sums, 2):
        v = tuple(x-y for x, y in zip(a, b, strict=True))
        rows.add(max(v, tuple(-x for x in v)))
    return sorted(rows)


def determinant(rows):
    total = 0
    for j, entry in enumerate(rows[0]):
        if entry:
            child = tuple(r[:j] + r[j+1:] for r in rows[1:])
            total += (-1)**j * entry * minor(child)
    return total


@lru_cache(None)
def minor(rows):
    return determinant(rows) if rows else 1


def determinant_test(n):
    rows = pair_rows(n)
    doubled = {v for v in rows if all(x % 2 == 0 for x in v)}
    require(len(doubled) == n*(n+1)//2, n, doubled)
    cases = equal = 0
    for matrix in combinations(rows, n):
        cases += 1
        value = abs(determinant(matrix))
        require(value <= 2**n, matrix, value)
        if value == 2**n:
            require(any(r in doubled for r in matrix), matrix)
            equal += 1
    require(equal > 0, n, equal)
    minor.cache_clear()
    return cases, equal


if __name__ == "__main__":
    print("q, nonzero masks without opposites, nonzero masks of order > q/2")
    for size in (2, 4, 8, 16):
        print(size, *polynomial_test(size))
    print("rank, row sets up to sign and order, equality cases")
    for rank in range(1, 5):
        print(rank, *determinant_test(rank))
