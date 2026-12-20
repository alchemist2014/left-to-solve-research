"""Cross-check the independent reconstruction and reject corrupted traces."""

from fractions import Fraction as F
import unittest

if __debug__:
    from checks.apex.oracle import Case, LEAF, Tree
    from checks.size.verify_lower import one_level, case
    from checks.size.verify_walk import expect, verify


@unittest.skipUnless(__debug__, "proof verification requires assertions")
class CrossCheck(unittest.TestCase):
    def test_tie_between_probes(self):
        row = one_level(2, 4, F(1), F(10, 17))
        self.assertEqual(row["first_side"], 2)
        self.assertEqual(F(row["online"], row["scale"] ** 2), F(3200, 17))
        full = case(2, 1, 1, 4, F(1), F(10, 17))
        self.assertEqual(full["physical_zero"], row["online"])
        self.assertEqual(full["informed_positive"], row["informed_positive"])

    def test_physical_reconstruction(self):
        tree = Tree((LEAF, (LEAF, LEAF)))
        world = Case(tree, (1, 1, 2), {0, 2})
        trace = expect(world, 0)
        self.assertEqual(trace.log, [(0, False), (2, False), (3, True), (1, True)])
        self.assertEqual(trace.cost, 2)
        self.assertEqual(len(trace.notes), 2)
        self.assertEqual(trace.notes[0]["owner"], (0, 0))
        self.assertEqual(trace.notes[1]["owner"], (0, 2))
        self.assertIsNone(trace.notes[1]["credit"])
        verify(world, trace)
        trace.notes[0]["marker"] += 1
        with self.assertRaises(AssertionError):
            verify(world, trace)

    def test_fresh_bucket_and_tape_rejection(self):
        tree = Tree((LEAF, (LEAF, LEAF)))
        world = Case(tree, (1, 8, 9), {0, 2})
        trace = expect(world, 0, pilot=True)
        verify(world, trace)
        self.assertEqual(sum(width == 30 for width, _ in trace.draws), 2)
        self.assertTrue(any(rec["pilot"] for rec in trace.notes))
        trace.draws.insert(1, (3, 0))
        with self.assertRaises(AssertionError):
            verify(world, trace)

    def test_narrow_mixture_reversal(self):
        tree = Tree(((LEAF, LEAF), (LEAF, LEAF)))
        world = Case(tree, (1, F(11, 10), 1, F(11, 10)), {0, 1, 4})
        for antichain, mixture in ((False, 0), (False, 15)):
            trace = expect(world, 1, narrow=True, antichain=antichain, mixture=mixture)
            verify(world, trace)
            self.assertEqual(trace.draws[0], (4, mixture))
            self.assertEqual(bool(trace.notes), mixture == 15)
