"""Large-index arithmetic on synthetic policy state, separate from walk tests."""

from fractions import Fraction as F
from math import lcm
from types import SimpleNamespace
from unittest import TestCase

from ctp import cells
from tests.test_cells import Tape


class Limits(TestCase):
    def test_weak_history_mark_skips_and_duplicate_keeps_maximum(self):
        # At N = 2^38 the mark increment is (1/4)/U. A mark at position
        # two with q=1/4 cuts at equality when position one is available.
        # Without position one the same mark can be skipped.
        roads = SimpleNamespace(
            bits=40, price=(3, 2, 1, 1), order=lambda rng: (0, 1, 2, 3)
        )
        whole, half = (1 << 40) - 1, (1 << 39) - 1
        tape = Tape([(40, word) for word in (whole, half, whole)])
        rule = cells._History(roads, F(4), tape, None)
        rule.N, rule.h = 1 << 38, F(1)
        rule.start_block()
        rule.failure(2, F(1, 4), False, 1, None, None)
        self.assertEqual(rule.pick([0, 1, 3]), (1, F(1, 2)))
        self.assertEqual(rule.pick([0, 3]), (3, F(1, 4)))

        # A subsequent stronger mark stops at 3/4. Repeating the original
        # weak mark must leave this stronger threshold in force.
        rule.failure(2, F(1, 4), False, 1, None, None)
        rule.failure(2, F(1, 4), False, 1, None, None)
        self.assertEqual(rule.pick([0, 3]), (0, F(3, 4)))
        self.assertEqual(tape.count, 3)

    def test_square_root_cutoff_binds_at_an_exact_rational(self):
        # N = 2^16 gives Q=85 and scale 17/16. Equal records at q make
        # X(q)=1. Use 85*27^2 records so sqrt(C/count) is exactly rational.
        # Common penalties before both live positions cancel in the score.
        n, count = 1 << 16, 85 * 27**2
        scale, q = F(17, 16), F(1, 100)
        root = scale**6 / 27
        coefficient = 85 * scale**12
        b0 = (coefficient / n + (q - 1) ** 2) / (16 * scale**2)
        extra = F(1, 1 << 100)
        self.assertLess(count, n)
        self.assertEqual(count * root**2, coefficient)
        self.assertLess(root + extra, b0)
        for delta, arm in ((0, 0), (extra, 1)):
            with self.subTest(delta=delta):
                first = q + root + delta
                cap = lcm(first.denominator, q.denominator)
                raw = (int(first * cap), int(q * cap))
                roads = SimpleNamespace(price=raw, order=lambda rng: (0, 1))
                rule = cells._Additive(roads, F(cap), Tape([(40, 1)]), None)
                rule.N, rule.h = n, F(1)
                rule.start_block()
                rule.values = [raw[1]] * count
                self.assertEqual(rule.pick([0, 1]), (arm, q))
