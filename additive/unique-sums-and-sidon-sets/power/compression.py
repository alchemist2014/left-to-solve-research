"""Exact finite controls for the short-interval projection. Python 3.10+.

Here P counts UNORDERED pairs of distinct nonloop directed edges whose
difference vectors agree modulo two. If ordered pairs including repetition
are counted instead, their number is 2P + N(N-1). The triple count below
is unordered as well. Multiplication by six gives the ordered count.

The prime 37 tests the rank and first-moment identities, not the asymptotic
choice of a prime. The numerical checks concern the fixed parameter block.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb

if not __debug__:
    raise RuntimeError("Run without Python optimization.")

PRIME = 37
GRID = tuple(product(range(-1, 2), repeat=2))


def parity(point):
    return tuple(x % 2 for x in point)


def geometry(dim):
    """Examine every unordered triple of distinct possible difference vectors."""
    grid = tuple(product(range(-2, 3), repeat=dim))
    lines = Counter()
    collinear = 0
    for a, b, c in combinations(grid, 3):
        u = [y-x for x, y in zip(a, b)]
        v = [y-x for x, y in zip(a, c)]
        assert any(x % PRIME for x in u)
        minors = [u[i]*v[j]-u[j]*v[i] for i, j in combinations(range(dim), 2)]
        assert all(abs(x) <= 32 for x in minors)
        assert any(minors) == any(x % PRIME for x in minors)
        if not any(minors):
            assert len({parity(a), parity(b), parity(c)}) < 3
            lines.update(((a, b), (a, c), (b, c)))
            collinear += 1
    # For each pair, count the possible third points on its line.
    assert max(lines.values()) + 2 == 5
    return comb(len(grid), 3), collinear


def counts(ids):
    """Return edge list and predicted totals over all PRIME**2 maps."""
    edges = tuple(permutations(ids, 2))
    differences = [(GRID[j][0]-GRID[i][0], GRID[j][1]-GRID[i][1]) for i, j in edges]
    mult = Counter(differences)
    if max(mult.values(), default=0) > 2:
        return None
    n = len(ids)
    doubles = sum(x == 2 for x in mult.values())
    P = sum(comb(x, 2) for x in Counter(map(parity, differences)).values())
    R = max(Counter(parity(GRID[i]) for i in ids).values())
    assert 2*P + len(edges) <= n**3 * R
    repeated = distinct = rank_two = 0
    for a, b, c in combinations(differences, 3):
        if a == b or b == c or a == c:
            assert not (a == b == c)
            repeated += 1
        elif (b[0]-a[0])*(c[1]-a[1]) == (b[1]-a[1])*(c[0]-a[0]):
            distinct += 1
        else:
            rank_two += 1
    assert repeated == doubles*(len(edges)-2)
    assert distinct <= 6*P
    assert repeated+distinct+rank_two == comb(len(edges), 3)
    expected = PRIME*(repeated+distinct) + rank_two
    assert 6*expected <= n**6 + PRIME*(6*doubles*n*n + 36*P)
    return ids, edges, expected


def all_maps():
    """Check sum preservation on both halves of the entire grid before deletion."""
    for a, b in product(range(PRIME), repeat=2):
        x = tuple((a*i+b*j) % PRIME for i, j in GRID)
        for high in (False, True):
            half = [i for i, v in enumerate(x) if (v > PRIME//2) == high]
            sums = {}
            for i, j in combinations_with_replacement(half, 2):
                original = (GRID[i][0]+GRID[j][0], GRID[i][1]+GRID[j][1])
                image = x[i]+x[j]
                assert sums.setdefault(original, image) == image
        yield x


def restrict(x, ids, edges, freq, budget):
    """Remove vertex collisions and surplus edges, then keep the larger half."""
    keep = {x[i]: i for i in ids}
    live = set(keep.values())
    if any(c > 2 for c in freq.values()):
        for i, j in edges:
            d = (x[j]-x[i]) % PRIME
            if freq[d] > 2:
                live.discard(i)
                freq[d] -= 1
    assert len(ids)-len(live) <= budget
    counts = Counter((x[j]-x[i]) % PRIME for i, j in permutations(live, 2))
    assert 0 not in counts and max(counts.values(), default=0) <= 2
    low = [x[i] for i in live if x[i] <= PRIME//2]
    high = [x[i] for i in live if x[i] > PRIME//2]
    retained = sorted(max((low, high), key=len))
    assert 2*len(retained) >= len(live)
    if retained:
        assert retained[-1]-retained[0] <= PRIME//2
    actual = Counter(v-u for u, v in combinations(retained, 2))
    assert 0 not in actual and max(actual.values(), default=0) <= 2
    if 2*budget < len(ids):
        assert 4*len(retained) >= len(ids)


def projections():
    maps = list(all_maps())
    totals = Counter()
    for n in range(1, len(GRID)+1):
        for ids in combinations(range(len(GRID)), n):
            info = counts(ids)
            if info is None:
                continue
            _, edges, expected = info
            total = collisions = 0
            for x in maps:
                freq = Counter((x[j]-x[i]) % PRIME for i, j in edges)
                triples = sum(comb(c, 3) for c in freq.values())
                pairs = freq[0]//2
                assert 2*pairs == freq[0]
                total += triples
                collisions += pairs
                restrict(x, ids, edges, freq, triples+pairs)
            assert total == expected
            assert collisions == PRIME*comb(n, 2)
            totals["sets"] += 1
            totals["set-map pairs"] += len(maps)
            totals["unordered triple collisions"] += total
    return totals


def block():
    D, R, K = 20_000, 2**153, 2**68_510
    root = 13**(D//2)
    H = root**3
    # Cross multiply to compare exact integers. The factor two in the
    # first-deletion count is an absolute constant outside the rate.
    assert (R**4*K**2)**2 < K**3 * root**2
    assert (2**D*R**2*K**4)**2 < K**3 * H**4
    assert R**2 < K


if __name__ == "__main__":
    block()
    print("Fixed-block comparisons passed.")
    for m in (1, 2, 3):
        triples, on_lines = geometry(m)
        print(f"Dimension {m}: {triples} distinct-vector triples, {on_lines} collinear.")
    print(f"All nonempty admissible subsets of the 3-by-3 signed grid, p={PRIME}.")
    print(dict(projections()))
