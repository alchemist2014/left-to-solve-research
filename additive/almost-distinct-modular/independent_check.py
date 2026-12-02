"""Independent integer verification. Run with Python 3.10+ and no packages."""

from collections import Counter
from hashlib import sha256
import json
from math import gcd


def witness(n):
    q = 7
    modulus = (1 << n) + 1
    high = 11  # 2^10 < 4*7^3 <= 2^11
    low = n - high
    # Solve 1 + a*N = q*unit by checking the seven numerators.
    a, = (a for a in range(q) if (1 + a * modulus) % q == 0)
    unit = (1 + a * modulus) // q

    def magnitude(value):
        return abs((unit * value + modulus // 2) % modulus - modulus // 2)

    multipliers, edits, coins = [], [], []
    for bit in range(n):
        power = 1 << bit
        if bit < low:
            candidates = [u for u in range(-49, 50, 2) if a * power * u % q == 1]
            assert len(candidates) == q
            digest = sha256(f"modular-subset-v1/{bit}".encode("ascii")).hexdigest()
            u = candidates[int(digest, 16) % q]
            multipliers.append(u)
            coins.append(magnitude(power * u))
        else:
            value, edit = min((magnitude(power + e), e) for e in range(q))
            edits.append(edit)
            coins.append(value)
    assert 0 not in coins and len(set(coins)) == n
    return modulus, multipliers, edits, coins


def backwards(multipliers, radius, terminals):
    """At carry c, count low input suffixes ending in one of the given states."""
    # Every absolute carry after the next bit is at most max(|c|, |u|).
    counts = [int(c in terminals) for c in range(-radius, radius + 1)]
    for u in reversed(multipliers):
        previous = []
        for c in range(-radius, radius + 1):
            if c % 2:
                previous.append(counts[radius + (c + u) // 2] + counts[radius + (c - u) // 2])
            else:
                previous.append(2 * counts[radius + c // 2])
        counts = previous
    return counts


def collision_certificate(n):
    modulus, multipliers, edits, coins = witness(n)
    low = len(multipliers)
    high_words = 1 << len(edits)
    subset_total_span = sum(abs(u) << i for i, u in enumerate(multipliers))
    subset_total_span += ((high_words - 1) << low) + sum(edits)
    max_wrap = subset_total_span // modulus
    # For an ordered collision with edited total difference z*N,
    # c0=z+E_x-E_y and cL=Y-X-z*2^H, using high words X,Y as integers.
    assert max_wrap <= 2
    initial_limit = max_wrap + sum(edits)
    radius = max(initial_limit, max(map(abs, multipliers)))
    alive = backwards(multipliers, radius, set(range(-radius, radius + 1)) - {0})
    union = sum(alive[radius - initial_limit:radius + initial_limit + 1])

    # Enforce both endpoint conditions, counting ordered pairs of distinct words
    # exactly. The identical pair has z=0, Y=X and c0=cL=0. For fixed c0 and
    # input low word, parity determines every output low bit, including at c=0.
    edit_sums = [0]
    for edit in edits:
        edit_sums += [value + edit for value in edit_sums]
    endpoints = {}
    for end in range(-radius, radius + 1):
        starts = Counter()
        for z in range(-max_wrap, max_wrap + 1):
            displacement = end + z * high_words
            if not z and not displacement:
                continue
            for x in range(max(0, -displacement), min(high_words, high_words - displacement)):
                starts[z + edit_sums[x] - edit_sums[x + displacement]] += 1
        if starts:
            endpoints[end] = starts
    pairs = 0
    for end, starts in endpoints.items():
        counts = backwards(multipliers, radius, {end})
        pairs += sum(freq * counts[radius + start] for start, freq in starts.items())
    assert pairs % 2 == 0 and pairs <= union * high_words

    if n <= 18:
        # Independent enumeration of all subsets of the final positive coins.
        totals = [0]
        for coin in coins:
            totals += [(s + coin) % modulus for s in totals]
        fibers = Counter(totals)
        assert pairs == sum(m * (m - 1) for m in fibers.values())
    else:
        assert 10**6 * union < (1 << low)
        assert 10**10 * pairs < (1 << n)
        assert 7 * max(coins) == modulus + 29 * (1 << 2035)
        assert 10**6 * max(coins) < 143364 * modulus
    # A residue of multiplicity m >= 2 accounts for m nonunique subsets and
    # m-1 lost residues relative to 2^n, against m*(m-1) ordered pairs.
    return dict(n=n, low_bits=low, high_edits=edits, max_abs_wrap=max_wrap,
                initial_carry_limit=initial_limit, maximum_coin=max(coins),
                maximum_coin_bit=coins.index(max(coins)),
                low_words_times_multiplicity_surviving=union,
                ordered_distinct_collision_pairs=pairs,
                nonunique_subset_count_upper_bound=pairs,
                distinct_residue_count_lower_bound=(1 << n) - pairs // 2,
                unique_fraction_lower_numerator=(1 << n) - pairs,
                unique_fraction_denominator=1 << n)


def possible_dilations(n, bound):
    """Invert x -> ||2*x|| on intervals and enforce the bound after every step."""
    modulus = (1 << n) + 3
    intervals = [(1, bound)]
    for _ in range(n - 1):
        pieces = []
        for first, last in intervals:
            for lo, hi in [(first, last), (modulus - last, modulus - first)]:
                left, right = (lo + 1) // 2, min(hi // 2, bound)
                if left <= right:
                    pieces.append((left, right))
        intervals = []
        for left, right in sorted(pieces):
            if intervals and left <= intervals[-1][1] + 1:
                intervals[-1] = (intervals[-1][0], max(intervals[-1][1], right))
            else:
                intervals.append((left, right))
    return [x for a, b in intervals for x in range(a, b + 1) if gcd(x, modulus) == 1]


def shift_three(n):
    optimum = 3 * (1 << (n - 3)) + 1
    first = ((1 << (n - 1 - n % 2)) + 1) // 3
    expected = [first, first * 2] if n % 2 else [first]
    assert possible_dilations(n, optimum - 1) == []
    assert possible_dilations(n, optimum) == expected


def unrestricted_shift_three(n):
    """Search all increasing positive lists up to the claimed optimum; prune collisions."""
    modulus = (1 << n) + 3
    optimum = 3 * (1 << (n - 3)) + 1
    ring_mask = (1 << modulus) - 1
    solutions = Counter()

    def extend(previous, remaining, support):
        if not remaining:
            solutions[previous] += 1
            return
        for coin in range(previous + 1, optimum - remaining + 2):
            added = ((support << coin) & ring_mask) | (support >> (modulus - coin))
            if not (added & support):
                extend(coin, remaining - 1, support | added)

    extend(0, n, 1)
    assert list(solutions) == [optimum]
    return dict(n=n, optimum=optimum, optimal_normalized_sets=solutions[optimum])


if __name__ == "__main__":
    dimensions = list(range(3, 129)) + [256, 512]
    for n in dimensions:
        shift_three(n)
    print(json.dumps(dict(collision_certificates=[collision_certificate(n) for n in (16, 17, 18, 2048)],
                          shift_three_dimensions=dimensions,
                          unrestricted_shift_three=[unrestricted_shift_three(n) for n in range(3, 7)]),
                     indent=2))
