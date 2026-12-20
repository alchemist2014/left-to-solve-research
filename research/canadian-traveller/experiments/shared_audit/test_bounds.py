"""Refutation cases for the independent interval pricing and branch checker."""
from itertools import combinations, product
from math import inf
import unittest

from .bounds import DEN, audit, build_states, cover


class Bounds(unittest.TestCase):
    def test_all_intervals(self):
        for lengths in product((1, 4, 7), repeat=4):
            for cap in (0, 5, 7, -1):
                reports = [sum(1 << k for k in range(i, j))
                           for i, j in combinations(range(5), 2)
                           if j == i+1 or cap == -1 or sum(lengths[i:j]) <= cap]
                best = [inf]*16
                for flags in range(1 << len(reports)):
                    paid = 0
                    for q, report in enumerate(reports):
                        if flags >> q & 1:
                            paid |= report
                    best[paid] = min(best[paid], flags.bit_count())
                for wanted in range(16):
                    marks = {q for q in range(4) if wanted >> q & 1}
                    self.assertEqual(cover(lengths, marks, cap),
                                     min(best[x] for x in range(16) if x & wanted == wanted))

    def test_complete_k4(self):
        rows = [[(i, 1), (j, 1)] for i, j in combinations(range(4), 2)]
        states = build_states([[3]]*4, [(i, 0) for i in range(4)], rows, 0)
        forced = ['pack', [[r, DEN] for r in range(3)]]
        triangle = ['pack', [[r, DEN//2] for r in range(3, 6)]]
        tree = ['chain', 0, [forced, triangle]]
        info = audit(states, len(rows), tree, 3)
        self.assertEqual(info['branches'], 1)
        self.assertEqual(info['packings'], 2)
        for invalid in (['chain', 0, [forced]], ['chain', 0, [forced, forced]],
                        ['chain', 0, [forced, ['pack', [[3, DEN], [4, DEN]]]]],
                        ['pack', [[0, 100*DEN]]], ['pack', [[True, DEN]]]):
            with self.assertRaises(ValueError):
                audit(states, len(rows), invalid, 3)
        with self.assertRaises(ValueError):
            audit(states, len(rows), tree, 4)

    def test_absence_and_penalty(self):
        states = build_states([[3]], [(0, 0)], [[(0, 1)]], 0)
        tree = ['chain', 0, [['missing', 0], ['pack', []]]]
        self.assertEqual(audit(states, 1, tree, 1)['missing'], 1)
        paid = ['pack', [[0, 17*DEN]]]
        self.assertEqual(audit(states, 1, paid, 1)['penalized_chains'], 1)
        for wrong in (['missing', 0], ['missing', 1], ['pack', [[0, DEN], [0, 1]]]):
            with self.assertRaises(ValueError):
                audit(states, 1, wrong, 1)
        with self.assertRaises(ValueError):
            audit(states, 1, paid, 2)

    def test_opposite_ends(self):
        rows = [[(0, 1), (1, 1)], [(0, 2)], [(1, 2)]]
        for cap, price in ((0, 3), (5, 2), (7, 1), (-1, 1)):
            data = build_states([[3, 1, 3]], [(0, 0), (0, 1)], rows, cap)
            self.assertEqual(dict(data[0])[(0, 1, 2)], price)
            tree = ['pack', [[1, 4*DEN], [2, 4*DEN]]]
            self.assertEqual(audit(data, len(rows), tree, price)['packings'], 1)
            with self.assertRaises(ValueError):
                audit(data, len(rows), tree, price+1)


if __name__ == '__main__':
    unittest.main()
