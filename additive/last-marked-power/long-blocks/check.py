"""Enumerate normalized marked binary blocks with two external coins, omitting M."""
from collections import Counter
from itertools import combinations
from math import comb, gcd
import argparse
import hashlib
import json


def fold(x, modulus):
    return min(x % modulus, -x % modulus)


def mask_run(coins):
    best = current = 0
    for coin in coins:
        current = 0 if coin % 2 else current + 1
        best = max(best, current)
    return best


def physical_run(coins, modulus):
    half = modulus // 2
    available = {fold(x, modulus) for x in coins}
    best = 0
    for u in range(1, half):
        if gcd(u, half) != 1:
            continue
        x = fold(2 * u, modulus)
        seen = set()
        while x in available and x not in seen:
            seen.add(x)
            x = fold(2 * x, modulus)
        best = max(best, len(seen))
    return best


def literal(coins, modulus):
    return {sum(q) % modulus for k in range(len(coins)+1) for q in combinations(coins,k)}


def enumerate_case(n):
    modulus = 2**n + 10
    half = modulus // 2
    h = n - 2
    w = 2**h
    counts = Counter()
    mask_counts = Counter()
    distribution = Counter()
    marked_misses = []
    keys = []
    for mask in range(1 << h):
        coins = []
        for i in range(h):
            p = 2**i
            coins.append(p if p % 2 == (mask >> i) & 1 else p + half)
        # The unique ordinary binary expansion of k gives its marked subset.
        starts = [0]
        for x in coins:
            starts += [(s+x) % modulus for s in starts]
        assert len(set(starts)) == w
        forbidden = [False] * modulus
        for s in starts:
            for t in starts:
                forbidden[(s-t) % modulus] = True
        allowed = [x for x in range(1, half) if not forbidden[x]]
        run = mask_run(coins)
        for a,b in combinations(allowed, 2):
            if forbidden[(b-a) % modulus] or forbidden[(a+b) % modulus]:
                continue
            values = coins+[a,b]
            distinct = len(literal(values, modulus))
            assert distinct == 2**n
            length = physical_run(values,modulus)
            assert length >= run
            odd = sum(x%2 for x in values)
            counts["survivors"] += 1
            counts["multi_odd"] += odd >= 2
            counts["marked_fail"] += run < 4
            counts["physical_fail"] += length < 4
            counts["multi_odd_marked_fail"] += run < 4 and odd >= 2
            counts["multi_odd_physical_fail"] += length < 4 and odd >= 2
            mask_counts[mask] += 1
            distribution[run,length] += 1
            keys.append((mask,a,b))
            if run < 4:
                marked_misses.append({"mask":mask, "oriented_block":coins, "external":[a,b],
                                      "odd_coins":odd, "marked_run":run, "physical_run":length})
    assert not (n == 10 and (counts["marked_fail"] or counts["physical_fail"]))
    if n == 9:
        assert counts["marked_fail"] > 0
    return {
        "rank": n, "marked_length": h, "modulus": modulus, "num_masks": 2**h,
        "candidate_pairs_per_mask": comb(half-1,2), "total_candidates": 2**h*comb(half-1,2),
        "counts":dict(counts), "successful_masks":dict(sorted(mask_counts.items())),
        "joint_length_distribution":[[a,b,c] for (a,b),c in sorted(distribution.items())],
        "marked_misses":marked_misses,
        "key_sha256":hashlib.sha256(json.dumps(keys,separators=(',',':')).encode()).hexdigest()
    }, keys


if __name__ == "__main__":
    arg = argparse.ArgumentParser()
    arg.add_argument("--keys", action="store_true", help="print rank, parity mask, and exterior pair for each leaf")
    options = arg.parse_args()
    results, keys = [], []
    for n in (9,10):
        result, leaves = enumerate_case(n)
        results.append(result)
        keys.extend((n,*leaf) for leaf in leaves)
    if options.keys:
        print("rank,mask,external_a,external_b")
        for key in keys:
            print(",".join(map(str,key)))
    else:
        print(json.dumps(results, indent=2))
