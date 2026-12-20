"""Check exact positive-length Bayesian values for the specified family."""

from fractions import Fraction as F
import unittest

if __debug__:
    from checks.size.verify_positive import perfect, slot_cost
    from checks.size.verify_lower import case, one_level


@unittest.skipUnless(__debug__, "proof verification requires assertions")
class PositiveLengths(unittest.TestCase):
    def test_first_in_range_case(self):
        K, N = 32768, 4096
        row = perfect(N, K, F(14, N))
        self.assertEqual(row["first_side"], 587)
        expected = F(112376869949572515003865983557, 160489178656692263377753341952)
        self.assertEqual(row["excess"], str(expected))
        self.assertGreater(expected, F(one_level(N, K, F(14, N))["excess"]))

    def test_small_cap(self):
        K, N = 65536, 8192
        a = F(1, 512)
        row = perfect(N, K, 14 * a / N, a)
        self.assertEqual(row["first_side"], 1172)
        self.assertEqual(
            F(row["excess"]),
            F(7778125080151743920042637423414913, 5316978376554056988801613412228399104),
        )

    def test_multiple_tree_levels(self):
        cases = (
            (1, 1, 4, 32, 1350832, 443904),
            (2, 1, 6, 32, 524612781, 126184392),
            (3, 1, 8, 32, 4373817344, 822337536),
            (2, 2, 10, 32, 323061585000, 50005085000),
        )
        for d, h, K, j, U, informed in cases:
            with self.subTest(K=K):
                row = slot_cost(2, d, h, K, F(1, j))
                self.assertEqual((row["online"], row["informed"]), (U, informed))

    def test_general_early_return_solver(self):
        N, K = 2, 4
        for delta, a in ((F(1), F(10, 17)), (F(1, 2), F(1, 2)), (F(3, 7), F(5, 6))):
            with self.subTest(delta=delta):
                physical = case(N, 1, 1, K, delta, a)
                row = perfect(N, K, delta, a)
                slot = slot_cost(N, 1, 1, K, delta, a)
                self.assertEqual(row["online"], physical["physical_positive"])
                self.assertEqual(slot["online"], row["online"])
                self.assertEqual(row["informed"], physical["informed_positive"])

    def test_assumptions_restricted(self):
        with self.assertRaises(ValueError):
            perfect(2, 5, F(1))
        with self.assertRaises(ValueError):
            perfect(5, 8, F(1))
        with self.assertRaises(ValueError):
            perfect(2, 4, F(1000))
        with self.assertRaises(ValueError):
            slot_cost(2, 1, 1, 4, F(1000))
