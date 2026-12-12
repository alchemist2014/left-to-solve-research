"""Enumerate the last-four perturbations. Compare sign classes by exact modular dilation."""
from itertools import product
from math import gcd
import json


def centered(value, modulus):
    return min(value % modulus, (-value) % modulus)


def check(rank):
    modulus = 2**rank + 10
    models = {}
    for offsets in product(range(5), repeat=4):
        if not any(v % 2 for v in offsets):
            continue
        if any(value < sum(offsets[:i]) for i, value in enumerate(offsets)):
            continue
        label = ''.join(map(str, offsets))
        coins = tuple(2**i + v for i, v in enumerate((0,) * (rank-4) + offsets))
        assert coins[-1] < modulus//2 and len(set(coins)) == rank
        assert all(coin > sum(coins[:i]) for i, coin in enumerate(coins))
        assert sum(coins) < modulus
        models[coins] = label

    mappings = {}
    for coins, name in models.items():
        # Any image that contains [1] uses an inverse of a coin, up to global sign.
        matches = []
        for coin in coins:
            if gcd(coin, modulus) != 1:
                continue
            dilation = pow(coin, -1, modulus)
            image = tuple(sorted(centered(x*dilation, modulus) for x in coins))
            if image in models:
                matches.append(models[image])
        assert matches.count(name) == 1
        mappings[name] = sorted(matches)

    classes = sorted({tuple(v) for v in mappings.values()})
    for group in classes:
        for name in group:
            assert tuple(mappings[name]) == group
    return classes


def next_even_prefix(row):
    # Positions measured after dividing the physical even coin by two.
    size = len(row)
    for j in range((size+1)//2):
        for x in range(6):
            if size == 1 and x > 2:
                continue
            merged = []
            for i, base in enumerate(row):
                inserted = row[(i-j) % size] + 5*((i-j)//size) + x
                high = row[i+1] if i+1 < size else 5
                if not base <= inserted <= high:
                    break
                merged.extend((base, inserted))
            else:
                yield (2*j+1,x), merged


if __name__ == '__main__':
    classes = check(10)
    assert len(classes) == 12 and sum(map(len, classes)) == 16
    for rank in range(11, 129):
        assert check(rank) == classes
    rows = [[0], [0,1], [0,1,1,2]]
    transitions = [list(next_even_prefix(row)) for row in rows]
    assert [len(opts) for opts in transitions] == [3,2,1]
    assert transitions[-1][0][0] == (1,0)
    print(json.dumps(dict(ranks=[10,128], classes=classes, rows=rows, extensions=transitions), indent=2))
