"""Regression points for the cyclic proof, its finite grids and failure example."""

from fractions import Fraction as F
from math import factorial
import unittest


@unittest.skipUnless(__debug__, "proof verification requires assertions")
class ProofChecks(unittest.TestCase):
    def test_finite_markers_and_wrong_tape(self):
        from checks.size.verify_cyclic import check, simple
        from ctp.sim import Action

        graph, source, target, closed = simple(13)
        trace = check(graph, source, target, closed, [0, 11, 0])
        self.assertEqual(trace.draws, [(18, 0), (12, 11), (21, 0)])
        self.assertEqual(len(trace.notes), 12)
        self.assertEqual(trace.log[-2:], [Action(24, True), Action(25, True)])
        self.assertEqual(trace.length, 24)
        with self.assertRaises(AssertionError):
            check(graph, source, target, closed, [0, 11, 0], alter=True)
        with self.assertRaises(AssertionError):
            check(graph, source, target, closed, [0, 4096])

    def test_target_circle_and_exact_probability(self):
        from checks.size.verify_cyclic_value import circle, bucket

        self.assertEqual(circle((2,)), (2,))
        self.assertEqual(circle((1, 1, 2, 3)), (7, 7, 7, 7))
        # A cheaper open leaf succeeds without any sampling or premium.
        row = bucket(((False, (1,)), (True, (2, 2)), (True, (2,))), 1)
        self.assertEqual(row["sweep"], 0)
        self.assertEqual(row["pre"], 0)
        self.assertEqual(row["success"], 1)
        self.assertEqual(row["draws"], 0)

        intervals = ((True, (1,)),) * 12 + ((False, (1,)),)
        row = bucket(intervals, 10)
        q = F(315, 4096)
        U = 2**18
        B = sum(F(1, factorial(i)) for i in range(22))
        acceptance = F((8 * U) // B, 8 * U)
        self.assertEqual(row["draws"], 1)
        self.assertEqual(row["success"], 1)
        # A draw of 12 saves two failed trips. An accepted draw of 11
        # saves one. The other outcomes pay for all twelve.
        self.assertEqual(row["pre"] + row["sweep"], 2 * (12 - 2 * q - q * acceptance))

    def test_canonical_at_new_failure_and_interval_erosion(self):
        from checks.size.verify_cyclic_value import bucket

        with self.assertRaises(AssertionError):
            bucket(((True, (2, 1)), (False, (1,))), 10)
        with self.assertRaises(AssertionError):
            bucket(((True, (1,)), (False, (1, 2))), 10)
        # Every missing group must be found before the next bucket.
        row = bucket(((True, (1,)), (True, (F(5, 4), F(3, 2)))), 1)
        self.assertEqual(row["success"], 0)
        self.assertGreater(row["sweep"] + row["pre"], F(9, 2))

    def test_bounds_on_discretization_and_separation(self):
        from checks.size.verify_cyclic_value import constants, separation
        from checks.size.verify_cyclic_nested import bound

        self.assertEqual(constants()["pay"], "11781/32")
        report = separation()
        self.assertGreater(report["cases"], 2000)
        self.assertGreater(report["equality"], 600)
        U, n1, n2, T, cost, claimed = bound(4096)
        self.assertEqual((U, n1, n2), (2**38, 274877235855, 84346389659))
        self.assertEqual(T, F(678251776, 348415))
        self.assertEqual(cost, F(5504995322328327881605, 612938150066520064))
        self.assertEqual(claimed, F(71795069, 8193))
        self.assertTrue(cost > 8981 > 8764 > claimed)
