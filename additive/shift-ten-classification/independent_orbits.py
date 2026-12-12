"""Enumerate all signed-unit equivalences among the admissible first-kind tails."""

from itertools import product
import json
from math import gcd


def audit(rank):
    modulus = 2**rank + 10
    tails = {}
    for offsets in product(range(5), repeat=4):
        if any(offsets[j] < sum(offsets[:j]) for j in range(4)):
            continue
        coins = [2**j for j in range(rank - 4)]
        coins += [2**(rank - 4 + j) + offset for j, offset in enumerate(offsets)]
        if sum(coin % 2 for coin in coins) >= 2:
            tails[frozenset(coins)] = "".join(map(str, offsets))

    pairs = set()
    extra_stabilizers = {}
    for multiplier in range(3, modulus // 2 + 1, 2):
        if gcd(multiplier, modulus) != 1:
            continue
        for coins, name in tails.items():
            residues = [(coin * multiplier) % modulus for coin in coins]
            target = tails.get(frozenset(min(x, modulus - x) for x in residues))
            if target == name:
                extra_stabilizers.setdefault(name, []).append(multiplier)
            elif target is not None:
                pairs.add(tuple(sorted((name, target))))

    return dict(rank=rank, tuples=len(tails), nontrivial_pairs=sorted(pairs),
                extra_stabilizers=extra_stabilizers)


if __name__ == "__main__":
    expected = [["0001", "0124"], ["0003", "0034"], ["0011", "1124"], ["0033", "0134"]]
    rows = [audit(rank) for rank in range(4, 15)]
    for row in rows[1:]:
        assert row["tuples"] == 16 and not row["extra_stabilizers"]
        assert list(map(list, row["nontrivial_pairs"])) == expected
    print(json.dumps(rows, indent=2))
