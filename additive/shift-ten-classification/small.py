"""Enumerate signed sets at ranks 4 to 7 and the multi-odd nonkernel branch at rank 8."""
import json
from itertools import product
from math import gcd


def families(rank, modulus):
    result = set()
    for increments in product(range(5), repeat=rank):
        if any(increments[i] < sum(increments[:i]) for i in range(rank)):
            continue
        coins = [2**i + increment for i, increment in enumerate(increments)]
        if sum(coin % 2 for coin in coins) < 2:
            continue
        for u in range(1, modulus, 2):
            if gcd(u, modulus) == 1:
                result.add(tuple(sorted(min(x*u % modulus, -x*u % modulus) for x in coins)))
    return result


def enumerate_sets(rank):
    modulus = 2**rank + 10
    mid = modulus//2
    full = (1 << modulus) - 1
    expected = families(rank, modulus)
    found = set()
    exceptions = set()
    total = 0
    signed = 0

    def search(coins, differences, choices, expand=False):
        nonlocal total, signed
        if len(coins) == rank:
            if expand:
                # Only normalize the exceptional branch in the extra rank-eight pass.
                if mid not in coins and sum(x % 2 for x in coins) >= 2:
                    for u in range(1, mid + 1, 2):
                        if gcd(u, modulus) == 1:
                            image = tuple(sorted(min(u*x % modulus, -u*x % modulus) for x in coins))
                            if image in expected:
                                found.add(image)
                            else:
                                exceptions.add(image)
                return
            total += 2**(rank - int(mid in coins))
            signed += 1
            if mid not in coins and sum(x % 2 for x in coins) >= 2:
                if coins in expected:
                    found.add(coins)
                else:
                    exceptions.add(coins)
            return
        # differences contains every difference of two subset sums, including zero.
        # A new coin is legal exactly when its bit is absent. Adding it shifts this
        # set in both directions as well as retaining every previous difference.
        legal = choices & ~differences
        while legal.bit_count() >= rank - len(coins):
            lowest = legal & -legal
            x = lowest.bit_length() - 1
            legal ^= lowest
            left = ((differences << x) & full) | (differences >> (modulus - x))
            right = ((differences << (modulus-x)) & full) | (differences >> x)
            search(coins + (x,), differences | left | right, legal, expand)

    if rank < 8:
        search((), 1, (1 << (mid+1)) - 2)
    else:
        # Every set containing a unit has a signed unit dilation containing 1.
        # Separately enumerate all sets having no unit.
        search((1,), 3 | (1 << (modulus-1)), (1 << mid) - 4, True)
        search((), 1, sum(1 << x for x in range(1, mid) if gcd(x, modulus) != 1), True)
        signed = total = None
    assert found == expected
    return dict(n=rank, modulus=modulus, signed_sets=signed, ordinary_sets=total,
                multi_odd_no_kernel_first_kind=len(found), other_multi_odd_no_kernel=len(exceptions),
                first_exception=min(exceptions) if exceptions else None)


if __name__ == '__main__':
    print(json.dumps([enumerate_sets(n) for n in range(4,9)], indent=2))
