"""Check integer allocation and its certificate against exhaustive search."""
import copy
from fractions import Fraction
from itertools import product
import random
import unittest

from experiments.staged.pool import optimize, fair_limit, restrict
from experiments.staged_audit.allocations import check_allocation, check_minimax, ties


class Allocation(unittest.TestCase):
    def test_price_gap_when_best_single_choice_is_unaffordable(self):
        row = [[(0,9),(1,1)]]
        proof = dict(choices=[0],rate=[0,1],distance=9,paid=0,gap=8)
        self.assertEqual(check_allocation(row,0,proof),0)

    def test_seeded(self):
        rng = random.Random(3211)
        for _ in range(150):
            curves, direct = [], []
            for _ in range(rng.randint(1, 5)):
                n = rng.randrange(1, 5)
                prices = sorted(rng.sample(range(8), n))
                baseline = rng.randrange(5, 21)
                lengths = sorted(rng.sample(range(baseline, 2 * baseline + 1), n), reverse=True)
                curves.append(list(zip(prices, lengths)))
                direct.append(baseline)
            trials = [(sum(q for q, w in c), sum(w for q, w in c),
                       max(Fraction(w, d) for (_, w), d in zip(c, direct)))
                      for c in product(*curves)]
            for cap in range(min(t[0] for t in trials), max(t[0] for t in trials) + 2):
                feasible = [(r, d) for q, d, r in trials if q <= cap]
                worst, fair_total = min(feasible)
                best = min(d for r, d in feasible)
                self.assertEqual(fair_limit(curves, direct, cap), worst)
                result = optimize(curves, cap)
                self.assertEqual(result['distance'], best)
                check_allocation(curves, cap, result)
                limits = [r for r, d in feasible if d == best]
                self.assertEqual(ties(curves, direct, cap, result),
                                 (len(limits), min(limits), max(limits)))
                other = optimize(restrict(curves, direct, worst), cap)
                self.assertEqual(other['distance'], fair_total)
                check_minimax(curves, direct, cap, other)
                fair_winners = [r for r, d in feasible if d == fair_total and r == worst]
                self.assertEqual(ties(restrict(curves, direct, worst), direct, cap, other),
                                 (len(fair_winners), worst, worst))

    def test_distinct_answers(self):
        curves = [[(0, 100), (1, 91), (2, 50)], [(0, 22), (1, 12)]]
        direct = [50, 12]
        for cap, total, ratio, second in [(1, 112, Fraction(11, 6), 113),
                                          (2, 72, Fraction(91, 50), 103)]:
            first = optimize(curves, cap)
            self.assertEqual(first['distance'], total)
            self.assertEqual(fair_limit(curves, direct, cap), ratio)
            other = optimize(restrict(curves, direct, ratio), cap)
            self.assertEqual(other['distance'], second)
            check_minimax(curves, direct, cap, other)
            with self.assertRaisesRegex(ValueError, 'smaller'):
                check_minimax(curves, direct, cap, first)
        bad = dict(choices=[1, 0], distance=113, paid=1, rate=[0, 1], gap=51)
        with self.assertRaisesRegex(ValueError, 'suboptimal'):
            check_allocation(curves, 1, bad)

    def test_tied_jump_and_wrong_claims(self):
        curves = [[(0, 20), (2, 14)], [(0, 20), (4, 8)]]
        result = optimize(curves, 5)
        self.assertEqual((result['distance'], result['paid']), (28, 4))
        self.assertGreater(result['gap'], 0)
        check_allocation(curves, 5, result)
        for key, value in [('choices', [0, True]), ('choices', [0, 4.0]),
                           ('choices', [2, 4]), ('choices', [0]), ('rate', [-1, 1]),
                           ('rate', [1, 0]), ('gap', 0), ('paid', 4.0),
                           ('distance', 27), ('junk', 11)]:
            altered = copy.deepcopy(result)
            altered[key] = value
            with self.assertRaises(ValueError):
                check_allocation(curves, 5, altered)

    def test_malformed(self):
        for curves in [[], [[]], [[(0, 3), (0, 1)]], [[(1, 3), (2, 4)]],
                       [[(True, 5)]], [[(1, 1.0)]], [[(2, 3)]]]:
            with self.assertRaises(ValueError):
                optimize(curves, 1)
            with self.assertRaises(ValueError):
                fair_limit(curves, [1], 1)
        with self.assertRaises(ValueError):
            fair_limit([[(0, 3)]], [False], 1)
        for cap in [1.0, -1, False]:
            with self.assertRaises(ValueError):
                optimize([[(0, 3)]], cap)
            with self.assertRaises(ValueError):
                fair_limit([[(0, 3)]], [1], cap)
            with self.assertRaises(ValueError):
                check_allocation([[(0, 3)]], cap, optimize([[(0, 3)]], 1))


if __name__ == '__main__':
    unittest.main()
