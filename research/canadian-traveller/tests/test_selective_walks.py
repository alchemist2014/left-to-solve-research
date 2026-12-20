"""Regression checks for the graph and fresh-coin enumerator."""

from collections import Counter
from fractions import Fraction as F
import unittest
from unittest.mock import patch

from checks.selective.walks import audit_case, bins, covering, predecessor
from ctp.select_rules import Rules
from tests.test_chain import fixture
from tests.test_selective import REPEAT

N = 1 << 24
B = F(13576438, N)
P = F(".739")


class ExactChecks(unittest.TestCase):
    def test_unrelated_arithmetic_for_all_coins(self):
        self.assertEqual(
            bins(("draw", "order", F(".870")), True), (1368674034, 3036627968, 1 << 32)
        )
        self.assertEqual(bins(("draw", "chain", F(".8906")), False), (14446195, N))
        self.assertEqual(bins(("draw", "ordinary"), False), (9227637, N))
        self.assertEqual(bins(("draw", "further"), True), (6710887, N))
        self.assertEqual(bins(("blocked", "reverse", 3, 5), True), (1, 2))
        with self.assertRaises(ArithmeticError):
            bins(("blocked", "retry", 2, 4), True)

    def test_two_exact_weights_with_two_settings(self):
        tr = fixture("sx900 sy920 xg10* yg10 gt10")
        stats = Counter()
        values = audit_case(*tr, 1000, frozenset(), stats)
        on, off = F(9217168, N), F(9227637, N)
        for b in (B, F(13892500, N)):
            self.assertEqual(values[b][0], 940 + 1800 * (b * on + (1 - b) * off))
            self.assertLessEqual(values[b][0], values[b][1])
        self.assertEqual(stats["leaves"], 4)
        self.assertEqual(stats["replays"], 4)
        self.assertEqual(stats["terminal"], 1)

    def test_predecessor_and_covering_share_the_same_observations(self):
        tr = fixture("sa860 at10* st1050")
        stats = Counter()
        costs = audit_case(*tr, 1000, frozenset(), stats)
        self.assertEqual(stats["paired"], 1)
        self.assertEqual(costs[B][0], 2770)
        self.assertEqual(costs[B][1], 1000 / P + 2 * (930 * B + 1000 * (1 - B)))
        self.assertEqual(stats["followed"], 1)

    def test_rejected_wrong_order_endpoint(self):
        tr = fixture(REPEAT)
        old = Rules.bins

        def off_by_one(rules, price):
            a, b = old(rules, price)
            return a + 1, b

        with (
            patch.object(Rules, "bins", off_by_one),
            self.assertRaises(ArithmeticError),
        ):
            audit_case(*tr, 1000, frozenset(), Counter())

    def test_constant_orders_fail_even_when_left_and_right_replays_agree(self):
        tr = fixture(REPEAT)
        for ends in ((0, 0), (0, 2**32), (2**32, 2**32)):
            with (
                self.subTest(ends=ends),
                patch.object(Rules, "bins", return_value=ends),
                self.assertRaises(ArithmeticError),
            ):
                audit_case(*tr, 1000, frozenset(), Counter())

    def test_small_and_disconnected_endpoint_prices(self):
        xy = {1: (0, 0), 4: (float("inf"), float("inf"))}
        expected = 1200 * (
            1 + 2 * (B * F(".98") + B * F(".6655") + (1 - B) * F(".6538"))
        )
        self.assertEqual(covering(1200, 1000, xy, B), expected)
        self.assertEqual(predecessor(1200 * P, 1000, xy, B), expected)
        self.assertTrue(
            all(
                type(x) is F
                for x in (
                    covering(1200, 1000, xy, B),
                    predecessor(1200 * P, 1000, xy, B),
                )
            )
        )
