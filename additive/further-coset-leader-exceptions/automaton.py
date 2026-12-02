"""Exact dimension from exponent intervals at length q**m+1, without listing its residues."""
from collections import Counter
from math import gcd


def digits(value, q, m):
    result = [0] * m
    for j in range(m - 1, -1, -1):
        value, result[j] = divmod(value, q)
    return tuple(result)


def merge(intervals):
    result = []
    for a, b in sorted(intervals):
        if result and a <= result[-1][1] + 1:
            result[-1] = (result[-1][0], max(b, result[-1][1]))
        else:
            result.append((a, b))
    return result


def _calculate(q, m, intervals, count_orbits):
    """Intervals are inclusive, over the ordinary representatives from 0 through q**m."""
    if q < 2 or m < 1:
        raise ValueError("q must be at least two and m positive")
    limit = q**m
    intervals = list(intervals)
    if any(a < 0 or b > limit or a > b for a, b in intervals):
        raise ValueError("supply nonwrapping inclusive exponent intervals")
    zero_survives = int(not any(a == 0 for a, _ in intervals))
    positive_words = [(max(a, 1) - 1, b - 1) for a, b in intervals if b > 0]
    forbidden = merge(positive_words + [(limit - 1 - b, limit - 1 - a)
                                        for a, b in positive_words])
    if forbidden == [(0, limit - 1)]:
        return zero_survives

    bounds = [digits(a, q, m) for pair in forbidden for a in pair]
    states = sorted({()} | {word[:j] for word in bounds for j in range(m)},
                    key=lambda w: (len(w), w))
    index = {word: j for j, word in enumerate(states)}
    complement = [index[tuple(q-1-x for x in word)] for word in states]
    digits_used = {x for word in bounds for x in word}
    cuts = sorted({0, q, *digits_used, *(x + 1 for x in digits_used)})
    powers = [q**i for i in range(m + 1)]

    def suffix_states(word):
        # Empty prefix is always an active start.
        return [word[j:] for j in range(len(word) + 1) if word[j:] in index]

    transitions = []
    for state in states:
        suffixes = suffix_states(state)
        suffix_info = []
        for suffix in suffixes:
            prefix = 0
            for x in suffix:
                prefix = q * prefix + x
            factor = powers[m - len(suffix) - 1]
            suffix_info.append((q * prefix, factor))
        edges = Counter()
        for a, b in zip(cuts, cuts[1:]):
            # The cylinder of each prefix plus digit a is an integer interval.
            # If completely forbidden, any extension has already violated a bound.
            for prefix, factor in suffix_info:
                left = (prefix + a) * factor
                right = left + factor - 1
                if any(lo <= left and right <= hi for lo, hi in forbidden):
                    break
            else:
                word = state + (a,)
                next_state = next(word[j:] for j in range(len(word)+1) if word[j:] in index)
                edges[index[next_state]] += b - a
        transitions.append(edges)
    lengths = {m}
    if count_orbits:
        lengths.update(g for g in range(1,m) if m % g == 0 and (m // g) % 2)
    traces = Counter()
    for start, finish in enumerate(complement):
        paths = {start: 1}
        for length in range(1, m + 1):
            updated = Counter()
            for old, value in paths.items():
                for dest, multiplicity in transitions[old].items():
                    updated[dest] += value * multiplicity
            paths = updated
            if length in lengths:
                traces[length] += paths.get(finish, 0)
    if not count_orbits:
        return zero_survives + traces[m]
    middle = (limit - 1) // 2
    constant = int(q % 2 == 1 and not any(a <= middle <= b for a, b in forbidden))
    fixed = 0
    for j in range(2 * m):
        p = gcd(j, 2 * m)
        fixed += constant if m % p == 0 else traces[p // 2]
    orbits, remainder = divmod(fixed, 2 * m)
    assert remainder == 0
    return zero_survives + orbits


def dimension(q, m, intervals):
    """Number of exponent positions surviving the cyclotomic closure."""
    return _calculate(q, m, intervals, False)


def orbit_count(q, m, intervals):
    """Number of surviving cyclotomic cosets, including zero when allowed."""
    return _calculate(q, m, intervals, True)


def leader_by_rank(q, m, rank):
    """Return the specified largest positive coset leader, with ranks starting at 1."""
    if rank < 1 or rank > orbit_count(q, m, [(0, 0)]):
        raise ValueError("rank outside the list of nonzero cosets")
    lo, hi = 1, q**m
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if orbit_count(q, m, [(0, mid - 1)]) >= rank:
            lo = mid
        else:
            hi = mid - 1
    return lo


def bch_dimension(q, m, start, distance):
    length = q**m + 1
    if not 1 <= distance <= length:
        raise ValueError("designed distance outside the length")
    if distance == 1:
        return length
    start %= length
    last = start + distance - 2
    if last < length:
        return dimension(q, m, [(start, last)])
    return dimension(q, m, [(start, length - 1), (0, last - length)])


def bose_distance(q, m, start, distance):
    """Maximum design distance up to length with the same code at this start."""
    lo, hi = distance, q**m + 1
    initial = bch_dimension(q, m, start, distance)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if bch_dimension(q, m, start, mid) == initial:
            lo = mid
        else:
            hi = mid - 1
    return lo
