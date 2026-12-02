"""Compare the all-gap inventory with the rotation action on actual residues."""
from functools import cache
import json
from math import comb, gcd


@cache
def phi(n):
    return sum(gcd(s, n) == 1 for s in range(1, n + 1))


def gap_inventory(d, p, h=1):
    budget = (d - p * h) // 2
    if budget < 1:
        return 0
    total = 0
    for r in range(1, gcd(p, budget) + 1):
        if p % r == 0 and budget % r == 0:
            blocks, weight = p // r, budget // r
            total += phi(r) * comb(weight + blocks - 1, blocks - 1) * 2 ** (weight - 1)
    assert total % p == 0
    return total // p


def residue_count(d):
    modulus = 2**d + 1
    return sum(gcd(2**step - 1, modulus) for step in range(2*d)) // (2*d) - 1


def check():
    last = 301
    for degree in range(1, last + 1, 2):
        counted = 1 + sum(gap_inventory(degree, p) for p in range(1, degree, 2))
        assert counted == residue_count(degree), degree
    return dict(odd_degrees=151, max_degree=last, final_positive_orbits=residue_count(last))


if __name__ == '__main__':
    print(json.dumps(check(), sort_keys=True))
