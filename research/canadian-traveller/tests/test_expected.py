from collections import Counter
from fractions import Fraction
from itertools import product
import unittest
from unittest.mock import patch

from checks.expected import profiles, representative, expected, phase_distribution
from ctp.graph import Graph
from ctp.bridge import navigate, RATIO, grid_bits
from ctp.schedule import shift
from ctp.sim import World


class Fixed:
    def __init__(self, index, branch):
        self.values = iter((index, branch))

    def getrandbits(self, b):
        value = next(self.values)
        assert 0 <= value < 1 << b
        return value


class Distribution(unittest.TestCase):
    def test_all_cell_boundaries(self):
        for bits, d, opt in product((4,5,6), (1,3,6), (8,17)):
            truth = Counter()
            for index in range(1 << bits):
                L = shift(index, bits, RATIO)*d
                word = []
                while True:
                    cls = representative(L)
                    self.assertLessEqual(cls, L)
                    self.assertEqual(tuple(x*L//4 for x in (1,3,4)),
                                     tuple(x*cls//4 for x in (1,3,4)))
                    word.append(cls)
                    if L >= opt:
                        break
                    L *= RATIO
                truth[tuple(word)] += 1
            self.assertEqual(truth, dict(profiles(bits, d, opt)))

    def test_exact_average(self):
        # Two equal first choices. The limit is public so the last route
        # after one failure is known to be open.
        g = Graph(4, [(0,1,99999), (1,3,1), (0,2,99999), (2,3,1)])
        closed = frozenset({1})
        outcomes = phase_distribution(g, 0, 3, closed, 100000, 100000, 1)
        self.assertEqual(sum(prob*cost for prob, ok, cost, found in outcomes), 199999)
        result, _ = expected(g,0,3,closed,100000,100000,1)
        self.assertEqual(result, 199999)
        b = grid_bits(g,1)
        total = 0
        for j, coin in product(range(1 << b), (0,1)):
            w = World(g,0,3,closed)
            navigate(g,0,3,w.attempt,k=1,bitsource=Fixed(j,coin))
            total += w.length
        self.assertEqual(result, Fraction(total, 2 << b))

    def test_empty_caps(self):
        g = Graph(3, [(0,1,2),(1,2,2),(0,2,10000)])
        c, _ = expected(g,0,2,frozenset({1}),4,10000,1)
        self.assertEqual(c, 10004)

    def test_budget_capped_before_precision(self):
        g = Graph(3, [(2,0,4),(2,1,4),(1,0,1)])
        cost, _ = expected(g,2,0,frozenset(),4,4,4)
        self.assertEqual(cost,Fraction(16843,4096))
        self.assertEqual(expected(g,0,0,frozenset(),0,0,1)[0], 0)

    def test_reject_invalid_distances_before_scaling(self):
        g = Graph(2,[(0,1,1)])
        # Interrupt an unguarded geometric sequence even if the guard regresses.
        with patch("checks.expected.first_scale",side_effect=AssertionError("scaled")):
            for d,opt in ((0,1),(-1,1),(3,2),(1,float("inf"))):
                with self.subTest(d=d,opt=opt):
                    with self.assertRaises(ValueError):
                        profiles(4,d,opt)
                    for k in (0,1,None):
                        with self.assertRaises(ValueError):
                            expected(g,0,1,frozenset(),d,opt,k)


if __name__ == '__main__':
    unittest.main()
