"""Exact independent checks on the finite group-ring steps in the projection audit."""
from collections import Counter
from itertools import combinations
from math import gcd
import json


def sub_sums(coins, modulus):
    sums = [0]
    for coin in coins:
        sums += [(a + coin) % modulus for a in sums]
    return sums


def det_bareiss(matrix):
    n = len(matrix)
    sign, last = 1, 1
    for i in range(n-1):
        k = next((j for j in range(i,n) if matrix[j][i]), None)
        if k is None:
            return 0
        if k != i:
            matrix[i],matrix[k] = matrix[k],matrix[i]
            sign = -sign
        pivot = matrix[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                value = pivot*matrix[j][k] - matrix[j][i]*matrix[i][k]
                assert value % last == 0
                matrix[j][k] = value // last
        last = pivot
    return sign*matrix[-1][-1]


def main():
    ranks = {}
    determinant_count = 0
    stress = None
    for rank in range(3, 6):
        big = 2**rank + 10
        m = big // 2
        counter = Counter()
        for coins in combinations(range(1, m+1), rank):
            sums = sub_sums(coins, big)
            if len(set(sums)) != 2**rank:
                continue
            counter['exact'] += 1
            holes = [0]*m
            for residue in set(range(big)) - set(sums):
                holes[residue % m] += 1
            assert sum(holes) == 10
            for a, b in combinations(coins, 2):
                for q in range(1,m+1):
                    if m % q == 0:
                        assert gcd(a,q)*gcd(b,q) <= 5*q
            assert all(sum(a % p == 0 for a in coins) <= 3 for p in range(2,m+1) if m%p == 0 and all(p%j for j in range(2,p)))
            for i,a in enumerate(coins):
                r = m // gcd(a,m)
                if r > 7:
                    continue
                counter['low_order_removals'] += 1
                signed = [sum((-1)**j * holes[(b-j*a) % m] for j in range(r))
                          for b in range(m)]
                projected = Counter(sub_sums(coins[:i]+coins[i+1:], m))
                assert signed == [2*(1-projected[b]) for b in range(m)]
                assert sum(signed) == 10
                reduced = [v//2 for v in signed]
                assert sum(abs(v) for v in reduced) <= 5*r
                if min(reduced) < 0:
                    counter['negative_coefficient_removals'] += 1
                if rank == 3:
                    matrix = [[reduced[(a-b)%m] for b in range(m)] for a in range(m)]
                    actual = abs(det_bareiss(matrix))
                    expected = 5 * 2**sum(gcd(c,m)-1 for k,c in enumerate(coins) if k != i)
                    assert actual == expected
                    determinant_count += 1
                if coins == (1,3,8) and a == 3:
                    stress = dict(coins=coins, removed=a, modulus=m, reduced=reduced)
        ranks[rank] = counter
    return dict(ranks=ranks, exact_reduced_resultants=determinant_count, signed_example=stress)


if __name__ == '__main__':
    print(json.dumps(main(),indent=2))
