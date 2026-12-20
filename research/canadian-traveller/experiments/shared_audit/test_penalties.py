"""Compare the weighted support calculation with every physical report subset."""
from itertools import combinations
import random
import unittest

from .prices import encode, penalties


def brute(lengths, weights, den, cap):
    offers = [sum(1 << p for p in range(i, j))
              for i, j in combinations(range(len(lengths)+1), 2)
              if cap == -1 or j == i+1 or sum(lengths[i:j]) <= cap]
    best = 0
    for subset in range(1 << len(offers)):
        paid = 0
        for q, report in enumerate(offers):
            if subset >> q & 1:
                paid |= report
        profit = -den*subset.bit_count()
        for (a, r), value in weights.items():
            offset = 0 if a == 1 else len(lengths)-r
            required = ((1 << r)-1) << offset
            if not required & ~paid:
                profit += value
        best = max(best, profit)
    return best


class Penalties(unittest.TestCase):
    def test_all_subsets(self):
        rng = random.Random(9311)
        for _ in range(65):
            n = rng.randint(2, 4)
            cm = [rng.choice((1, 3, 9, 30)) for _ in range(n)]
            charges = {(a, k): rng.randint(1, 50) for a in (0, 1) for k in range(1, n+1)
                       if rng.getrandbits(1)}
            for cap in (0, 4, 10, 30, -1):
                want = brute(cm, charges, 19, cap)
                got = penalties([cm], [(0, 0), (0, 1)], charges, 19, cap)
                self.assertEqual(want, got['penalty'])

    def test_same_position_across_claims(self):
        claims = [[0, 1, 7, [[0, 1, 7]]], [2, 1, 13, [[0, 1, 13]]]]
        _, stats = encode({'den': 10, 'claims': claims}, [0, 1, 2], [[1]], [(0, 0)], 0)
        self.assertEqual(stats['penalty'], 10)
        self.assertEqual(stats['lower'], 1)
        self.assertEqual(stats['claimed'], 20)


if __name__ == '__main__':
    unittest.main()
