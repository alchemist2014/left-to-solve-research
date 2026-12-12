"""Enumerate centered completions by physical subset sums, then test the rank argument."""

from itertools import combinations
import json


def check(run_length, rank_exponent):
    width = 2**run_length
    q = 2**rank_exponent
    half_modulus = q * width + 5
    modulus = 2 * half_modulus
    low_mask = sum(1 << (2 * i) for i in range(width))

    def rotate(bits, shift, size):
        shift %= size
        return ((bits << shift) & ((1 << size) - 1)) | (bits >> (size - shift))

    def rank(value):
        return ((q * value + half_modulus) // modulus) % q

    def valuation(value):
        return (value & -value).bit_length() - 1 if value else rank_exponent

    def exact_in_half_modulus(coins):
        bits = 1
        for coin in coins:
            translated = rotate(bits, coin, half_modulus)
            if translated & bits:
                return False
            bits |= translated
        return True

    counts = dict(h=run_length, q=q, high_lists=0, multi_odd=0, three_or_more_odd=0,
                  kernel_free_paired_completions=0, no_predecessor_cases=0,
                  normalized_anchors={})

    def visit(coins, start, mask):
        if len(coins) < rank_exponent + 1:
            for coin in range(start, half_modulus + 1):
                shifted_mask = rotate(mask, coin, modulus)
                if not shifted_mask & mask:
                    visit(coins + [coin], coin + 1, mask | shifted_mask)
            return

        counts["high_lists"] += 1
        odd = [coin for coin in coins if coin % 2]
        if len(odd) < 2:
            return
        counts["multi_odd"] += 1
        counts["three_or_more_odd"] += len(odd) >= 3
        signatures = set()
        for length in range(len(coins) + 1):
            for subset in combinations(coins, length):
                total = sum(subset)
                assert rank(total) == sum(rank(coin) for coin in subset) % q
                signatures.add((rank(total), total % 2))
        assert len(signatures) == 2 * q

        highest_odd = max(odd, key=lambda coin: valuation(rank(coin)))
        remaining = [coin for coin in coins if coin != highest_odd]
        assert sorted(valuation(rank(coin)) for coin in remaining) == list(range(rank_exponent))
        next_odd = max((coin for coin in odd if coin != highest_odd),
                       key=lambda coin: valuation(rank(coin)))
        v = valuation(rank(next_odd))
        top = [coin for coin in remaining if valuation(rank(coin)) > v]
        assert all(coin % 2 == 0 for coin in top)
        prefix = [2**i for i in range(run_length + v)] + [coin // 2 for coin in top]
        plus = (highest_odd + next_odd) // 2 % half_modulus
        minus = (highest_odd - next_odd) // 2 % half_modulus
        assert exact_in_half_modulus(prefix + [plus])
        assert exact_in_half_modulus(prefix + [minus])
        if half_modulus in coins:
            return
        assert plus not in (minus, -minus % half_modulus)
        counts["kernel_free_paired_completions"] += 1
        if half_modulus - 1 in coins:
            return
        counts["no_predecessor_cases"] += 1
        gap = abs(min(plus, half_modulus - plus) - min(minus, half_modulus - minus))
        assert gap in (1, 2)
        anchor = 1 if gap == 1 else half_modulus - 2
        assert anchor in coins
        label = "1" if gap == 1 else "M-2"
        counts["normalized_anchors"][label] = counts["normalized_anchors"].get(label, 0) + 1

    visit([], 1, low_mask)
    return counts


if __name__ == "__main__":
    print(json.dumps([check(h, s) for h in (6, 7) for s in (1, 2)], indent=2))
