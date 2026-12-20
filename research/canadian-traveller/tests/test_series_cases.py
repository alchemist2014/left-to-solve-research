"""Adversarial calls, commit and rewind behavior, and an independent oracle."""

from unittest import TestCase
from fractions import Fraction as F

from checks.series_cases import exercise, recognize
from checks.series import replay_one
from ctp.series import _Settings


def events(w, key):
    return [x for x in w.notes if x[0] == key]


class Scripted(TestCase):
    def test_local_rewind(self):
        a = ('S', 1, ('P', ('S', 1, -1), ('S', 1, 1)), 4)
        w = exercise(a, 2, expected=9)
        self.assertEqual([e.edge for e in w.log], [0, 1, 2, 1, 3, 4, 5])
        exercise(a, 2, marks=[1], expected=11)

    def test_frozen_selection(self):
        w = exercise(('S', ('P', -2, 5), ('P', 3, 4)), 2, factor=2, expected=8)
        self.assertEqual(len(events(w, 'search')), 1)
        self.assertEqual(len(events(w, 'choose')), 2)
        self.assertEqual([x[6] for x in events(w, 'choose')], [(2, 3), (2, 3)])
        self.assertEqual([x[4] for x in events(w, 'choose')], [5, 8])

    def test_strict_activation(self):
        w = exercise(('S', ('P', -1, -1, -2, 2), 3), 1, factor=2, expected=5)
        self.assertEqual([x[5] for x in events(w, 'failed')], [0, 0, 1])
        self.assertEqual(len(events(w, 'inner')), 1)
        exercise(('S', ('P', -1, 1), 3), 1, expected=4)

    def test_whole_cut(self):
        spec = ('P', 7, ('S', ('P', 4, 2), ('P', -2, -2, 6)))
        w = exercise(spec, 1, n=4, marks=[1], factor=2, expected=11)
        self.assertEqual(events(w, 'choose')[1][5], (1, 2))
        self.assertEqual(events(w, 'invoke'), [])

    def test_prefix_fresh_order(self):
        a = ('S', ('S', ('P', -3, 3), ('P', 5, 6)), 1)
        w = exercise(a, 1, reverse=[2], expected=10)
        self.assertEqual(len(events(w, 'inner')), 1)
        w = exercise(('S', ('P', -4, 4), ('P', -4, 4), 5), 1, expected=13)
        self.assertEqual(len(events(w, 'inner')), 2)

    def test_exhaustions(self):
        for a, cost in [
            (('S', ('P', -4, -4, 10), 5), 15),
            (('S', ('P', -4, 4), ('P', -5, 10)), 22),
            (('S', 5, ('P', -4, -4, 10)), 35),
        ]:
            with self.subTest(a=a):
                w = exercise(a, 1, expected=cost)
                self.assertEqual(len(events(w, 'round')), 2)

    def test_resets_and_priority(self):
        a = ('S', 4, ('P', -4, 4), ('P', -1, 9), ('P', -4, 4), ('P', -1, 9), 1)
        w = exercise(a, 1, expected=39)
        self.assertEqual(events(w, 'invoke')[-1][-1], 9)
        self.assertEqual(len(events(w, 'round')), 1)
        for x, y, cost, rounds in [(10, 6, 81, 2), (10, 1, 28, 1), (12, 6, 91, 3)]:
            a = ('S', 4, ('P', -4, 4), ('P', -1, x), ('P', -1, y), 1)
            w = exercise(a, 1, expected=cost)
            self.assertEqual(len(events(w, 'round')), rounds)
            if x == 12:
                self.assertEqual([t[1] for t in events(w, 'round')], [11, 22, 27])

    def test_active_disconnected_and_nested_pass(self):
        a = ('P', ('S', 4, ('P', -4, 4), -4, 1), 25)
        w = exercise(a, 1, expected=49)
        self.assertEqual(len(events(w, 'unavailable')), 1)
        w = exercise(('S', ('P', -5, ('S', 4, ('P', -4, 4))), 9), 1, factor=2, expected=25)
        self.assertEqual(len(events(w, 'pass')), 2)
        w = exercise(('P', ('S', ('P', -4, 4), 5), 30), 1, expected=9)
        self.assertEqual(len(events(w, 'inner')), 1)

    def test_fractional(self):
        for d in (1, 2):
            for hit in (False, True):
                w = exercise(
                    ('S', 500, ('P', -416, 416 + d)),
                    2,
                    stops=[1] if hit else [],
                    expected=916 + d + 1000 * hit,
                )
                p = events(w, 'decision')[0][5]
                self.assertLess(F(p - 1, 1 << 46), F(52 * d, 229))
                self.assertLessEqual(F(52 * d, 229), F(p, 1 << 46))

    def test_full_audit(self):
        self.assertGreater(recognize(4)['maps'], 60)
        a = ('S', 4, ('P', -4, 4), ('P', -1, 9), ('P', -4, 4), ('P', -1, 9), 1)
        for seed in range(25):
            result = replay_one(a, seed, settings=_Settings(2, 1, 208, 12, 1))
            self.assertGreaterEqual(result['cost'], 31)
            self.assertGreater(result['attempts'], 0)
