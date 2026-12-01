"""Exact checks for the two finite Erdős investigations. Python standard library."""
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import lcm
import json


def expected(n, h):
    binary = tuple(2**i for i in range(n))
    candidates = {binary[:-1] + (binary[-1] + h,)}
    if n >= 2 and h in (2, 3):
        candidates.add(binary[:-2] + (binary[-2] + 1, binary[-1] + h - 1))
    if n >= 2 and h == 2:
        candidates.add(tuple(sorted((2, 3) + binary[2:])))
    return candidates


def symmetric_scan(n, h):
    total = 2**n - 1 + h
    all_sums = (1 << (total + 1)) - 1
    center = 1 << (total // 2) if h % 2 else 0
    results = set()
    for lower in combinations(range(1, (total + 1) // 2), h // 2):
        target = all_sums ^ center
        for i in lower:
            target ^= (1 << i) | (1 << (total - i))
        seen = 1
        coins = []
        for _ in range(n):
            missing = target & ~seen
            if not missing:
                break
            coin = (missing & -missing).bit_length() - 1
            added = seen << coin
            if seen & added or added & ~target:
                break
            coins.append(coin)
            seen |= added
        if seen == target and len(coins) == n:
            results.add(tuple(coins))
    return results


def direct_scan(n, total):
    def visit(prefix, remaining, minimum):
        slots = n - len(prefix)
        if slots == 1:
            if remaining >= minimum:
                coins = prefix + (remaining,)
                sums = {sum(group) for k in range(n + 1) for group in combinations(coins, k)}
                if len(sums) == 2**n:
                    yield coins
            return
        largest = (remaining - slots * (slots - 1) // 2) // slots
        for coin in range(minimum, largest + 1):
            yield from visit(prefix + (coin,), remaining - coin, coin + 1)
    return set(visit((), total, 1))


def harmonic(n):
    denominator = lcm(*range(1, n + 1))
    weights = [denominator // k for k in range(1, n + 1)]
    best, winners = 0, []
    def visit(available, taken, score):
        nonlocal best, winners
        bound = score + sum(w for i, w in enumerate(weights) if available >> i & 1)
        if bound < best:
            return
        if not available:
            if score > best:
                best, winners = score, []
            if score == best:
                winners.append(tuple(taken))
            return
        bit = available & -available
        x = bit.bit_length()
        rest = available ^ bit
        after = rest
        for a in taken:
            last = 2*x-a
            if last <= n:
                after &= ~(1 << (last-1))
        visit(after, taken + [x], score + weights[x-1])
        visit(rest, taken, score)
    visit((1 << n) - 1, [], 0)
    return Fraction(best, denominator), sorted(winners)


def triple_deletion(n):
    triples = [sum(1 << (v-1) for v in (a, a+d, a+2*d))
               for d in range(1, n//2+1) for a in range(1, n-2*d+1)]
    @cache
    def solve(mask):
        for t in triples:
            if mask & t == t:
                return max(solve(mask ^ (1 << i)) for i in range(n) if t >> i & 1)
        return sum((Fraction(1,i+1) for i in range(n) if mask >> i & 1), Fraction(0))
    return solve((1 << n)-1)


if __name__ == '__main__':
    for n in range(1, 13):
        for h in range(4):
            got = symmetric_scan(n, h)
            assert got == expected(n, h), (n, h, got, expected(n,h))
            if n <= 5:
                assert got == direct_scan(n, 2**n-1+h)
    rows = []
    for n in range(1, 41):
        optimum, winners = harmonic(n)
        if n <= 18:
            assert triple_deletion(n) == optimum
        rows.append(dict(n=n, optimum=str(optimum), winners=winners))
    print(json.dumps(dict(hole_enumeration_n=[1,12], direct_enumeration_n=[1,5],
                          deletion_crosscheck_n=[1,18], harmonic=rows), indent=2))
