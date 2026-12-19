"""Independent finite checks for the cap-three ternary classification.

Run with Python 3.10+ and no optimization. The infinite reduction uses the
first differing mark, a split at 3**7, and a separate argument for a least
ternary token at least 3**5. Only the finite calculations are checked here.
All representation counts include diagonal pairs.
"""

from collections import Counter
from itertools import combinations_with_replacement, product


if not __debug__:
    raise SystemExit("Run with Python optimizations disabled.")


BLOCK = 3**7
WINDOW = 264
P = tuple(3**i for i in range(10))
LOW = tuple(p for p in P if p < BLOCK)
DOUBLE = {2 * p for p in P}
S = {0} | {a + b for a, b in combinations_with_replacement(P, 2)}
ALLOWED = (0, 2, 3)


def direct_prefix() -> None:
    """Enumerate all even prefixes, using no first-discrepancy restrictions."""
    limit = 3000
    states = [(0, 2)]
    largest = 1
    for total in range(4, limit + 1, 2):
        successors = []
        for marks in states:
            earlier = set(marks)
            count = sum(total - a in earlier for a in marks if 2 * a <= total)
            # The only new pair for this total would be (0,total).
            if count in ALLOWED:
                successors.append(marks)
            if count + 1 in ALLOWED:
                successors.append(marks + (total,))
        states = successors
        largest = max(largest, len(states))
    assert states == [tuple(sorted(x for x in S if x <= limit))]
    print(f"PASS  unique prefix through {limit}, peak {largest} states")


def old_pairs(n: int, limit: int) -> list[int]:
    """Count S-pairs with both marks strictly below n at even offsets."""
    assert 0 <= limit < n < P[-1]
    marks = [a for a in S if a < n]
    counts = Counter(a + b for a, b in combinations_with_replacement(marks, 2))
    return [counts[n + r] for r in range(0, limit + 1, 2)]


def extinction(old: list[int], add: bool = True) -> int:
    """First positive even offset with no allowed continuation.

    old[k] counts pairs already fixed at offset 2*k. At the first difference
    there are two such pairs. Each selected offset y adds one representation
    at y+s for every s in S. In these windows all offsets are smaller than
    the first difference, so two new marks cannot form a pair.
    """
    assert old[0] == 2
    states = [(0,)] if add else [()]
    for k in range(1, len(old)):
        r = 2 * k
        successors = []
        for chosen in states:
            count = old[k] + sum(r - y in S for y in chosen)
            for take in (False, True):
                if count + take in ALLOWED:
                    successors.append(chosen + (r,) if take else chosen)
        if not successors:
            return r
        states = successors
    raise AssertionError(("surviving offsets", 2 * (len(old) - 1), states[0]))


def one_high(z: int, x: int) -> int:
    # Three tokens below the block can carry to the leading power.
    return int(x in P) + sum(x - p in S for p in P if p < z)


def omissions() -> None:
    # Omit T+z. If z >= 27, the two low tokens at r <= 12 can
    # be matched to T and z in either order, once if they coincide.
    for z, end in ((3, 172), (9, 98), (27, 12)):
        if z < 27:
            counts = [one_high(z, z + r) for r in range(0, end + 1, 2)]
        else:
            counts = [2, 1, 2, 1, 0, 2, 2]
        assert counts == old_pairs(BLOCK + z, end)
        assert extinction(counts, add=False) == end
    print("PASS  omission offsets for z=3,9,>=27 are 172,98,12")


def small_token() -> None:
    # A first addition has four tokens and some repetition. If the leading
    # power is >= BLOCK and the smallest is <= 81, split off the high tokens.
    # The low part z satisfies z+r < BLOCK throughout this test.
    offsets = range(0, WINDOW + 1, 2)
    table = {}

    def test(case: str, z: int, high_sums: tuple[int, ...], old: list[int]) -> None:
        assert z + WINDOW < BLOCK
        # Check each formula separately on actual high tokens, including
        # both orders of the single and the doubled power when h=3.
        for high in high_sums:
            assert old == old_pairs(high + z, WINDOW), (case, high, z)
        table.setdefault(case, []).append(extinction(old))

    for a, b in product(LOW, repeat=2):
        if min(a, b) > 81:
            continue
        if a != b:
            z = 2 * a + b
            test("one high", z, (BLOCK,), [one_high(z, z + r) for r in offsets])
        if a <= b:
            z = a + b
            test("two equal highs", z, (2 * BLOCK,),
                 [2 * int(z + r in S) for r in offsets])
        if a == b:
            z = 2 * a
            test("two distinct highs", z, (4 * BLOCK,),
                 [3 * int(z + r in S) - int(z + r in DOUBLE) for r in offsets])
            test("three highs", a, (5 * BLOCK, 7 * BLOCK),
                 [2 * int(a + r in P) for r in offsets])

    results = {case: (len(ends), max(ends)) for case, ends in table.items()}
    assert results == {
        "one high": (40, 264),
        "two equal highs": (25, 162),
        "two distinct highs": (5, 82),
        "three highs": (5, 162),
    }, results
    for case, (number, end) in results.items():
        print(f"PASS  {case}, {number} low parts, last extinction at {end}")


def pure_offsets() -> None:
    # The reference offsets in a window without old pairs are P-1.
    # In shifted coordinates x=r+1 a first extra token u sees only
    # powers below u. These are the five fixed exceptional additions.
    for u, end in ((5, 129), (7, 43), (19, 37), (21, 39), (55, 85)):
        counts = [sum(x - p in S for p in P if p < u)
                  for x in range(u, end + 1, 2)]
        assert u + extinction(counts) == end
    print("PASS  pure exceptional additions 5,7,19,21,55")

    # For u=2a+1, a>=81 a power of three, the earlier powers contribute
    # exactly twice when 1+r is a power of three. Test the smallest a.
    offsets = range(0, 73, 2)
    kernel = [2 * int(1 + r in P) for r in offsets]
    u = 2 * 81 + 1
    assert kernel == [sum(u + r - p in S for p in P if p < u) for r in offsets]
    assert extinction(kernel) == 72

    # The same recurrence arises at 2T after the addition n=16m, T=9m.
    # The forced offsets P-1 below 2m contribute the kernel. The old pairs
    # contribute 1_S, exactly as if offset zero had been selected at 2T.
    m = 243
    n = 16 * m
    counts = old_pairs(n, 2 * m + 72)
    assert counts[m:] == [int(r in S) for r in offsets]
    assert kernel == [sum(2 * m + r - (p - 1) in S for p in P if p <= 2 * m)
                      for r in offsets]
    print("PASS  shared kernel dies at offset 72, including the 16m case")


if __name__ == "__main__":
    direct_prefix()
    omissions()
    small_token()
    pure_offsets()
