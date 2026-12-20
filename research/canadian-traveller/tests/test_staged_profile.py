"""Small raw-graph tests for all possible profiles of shared requirements."""
from fractions import Fraction as F

import unittest

from checks.profile import realize, reduction, enumerate_queries, minimum, validate, reservations


class Shapes(unittest.TestCase):
    def test_guarded_arm_length(self):
        from checks.profile import arm_length
        for g, b in ((F(2), -1), (F(1), 2), (F(3), 2), (2.0, 1)):
            with self.assertRaises(ValueError):
                arm_length(g, b)
        for g in (F(21,20), F(5, 4), F(2), F(19, 7), F(89, 30)):
            for b in range(8):
                a = arm_length(g, b)
                valid = lambda x: 3*x > g*(x+b) and (g-1)*x >= max(4, 2*b)
                self.assertTrue(valid(a))
                self.assertFalse(valid(a-1))

    def test_policy_enumeration(self):
        options = [[{1, 4}, {1, 2, 3}], [{4, 5}, {2, 3}]]
        self.assertEqual([minimum(options, b) for b in range(4)], [3, 1, 0, 0])

    def test_all_marginal_orders(self):
        for curve in [[1, 0], [3, 2, 0], [4, 2, 1, 0], [5, 3, 2, 0]]:
            for g in (F(1), F(2)):
                data = realize(2, curve, g)
                queries = enumerate_queries(data, complete=g > 1)
                self.assertEqual(len(queries), 2 if g == 1 else 6)
                self.assertEqual([minimum(queries, b) for b in range(len(curve))], curve)

    def test_infeasible_shapes(self):
        for curve in [[5, 3, 0], [0, 2], [4, 2, 2, 0], [3, 2], [2, True, 0], []]:
            with self.assertRaises(ValueError):
                validate(2, curve)
        for curve in ([0], (0,)):
            with self.assertRaises(ValueError):
                realize(2, curve, F(1))
            for g in (F(3, 2), F(2)):
                self.assertEqual(minimum(enumerate_queries(realize(2, curve, g), True), 0), 0)

    def test_exact_ordered_pairs(self):
        from checks.profile import all_pairs
        for r, curve in [(2, [1, 0]), (2, [3, 2, 0]), (3, [4, 3, 0])]:
            data = all_pairs(r, curve)
            queries = enumerate_queries(data, complete=True)
            self.assertEqual(len(queries), r*(r+1))
            self.assertEqual([minimum(queries, b) for b in range(len(curve))],
                             [curve[0]+r, *curve[1:]])
            for own in queries:
                self.assertTrue(min(map(len, own)) >= 1)

    def test_hardness(self):
        sets = [{0, 1}, {1, 2}, {0, 2}]
        for g in [F(1), F(4, 3), F(2), F(7, 3)]:
            for b in [1, 2]:
                data = reduction(3, sets, g, b)
                q = enumerate_queries(data, True)
                self.assertEqual(len(q), 12)
                self.assertEqual(minimum(q, b), 2)

    def test_reservations(self):
        self.assertEqual(reservations([5, 3, 2, 0]), [
            (1, 3, (3,)), (2, 5, (0, 1)), (3, 5, (0,))])


if __name__ == '__main__':
    unittest.main()
