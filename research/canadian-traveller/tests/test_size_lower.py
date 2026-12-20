"""Exact weighted costs for the hidden-address map in size.tex."""

from fractions import Fraction as F
import unittest

if __debug__:
    from checks.size.verify_lower import case, one_level, uniform


@unittest.skipUnless(__debug__, "lower verification requires assertions")
class SizeLower(unittest.TestCase):
    def test_first_in_range_game(self) -> None:
        game = one_level(4096, 32768, F(14, 4096))
        self.assertEqual(game["routes"], 134221824)
        self.assertEqual(game["size"], 671092738)
        self.assertEqual(game["first_side"], 587)
        self.assertEqual(game["scale"], 32768**4)
        excess = F(13396366828628985085952, 19131800968252690241069)
        self.assertEqual(game["excess"], str(excess))
        self.assertGreater(excess, F(2, 5))

    def test_uniform_margin_is_positive_before_rounding(self) -> None:
        bounds = uniform()
        self.assertGreater(F(bounds["uniform"]), F(7, 10))
        self.assertGreater(F(bounds["margin"]), F(1, 10**4))

    def test_capped_game_scales_tree_lengths_as_well_as_discount(self) -> None:
        alpha = F(1, 512)
        game = one_level(8192, 65536, 14 * alpha / 8192, alpha)
        excess = F(str(game["excess"]))
        self.assertGreater(excess, F(1, 1280))
        self.assertEqual(game["first_side"], 1172)
        self.assertEqual(excess, F(231806191210500524084363264, 158458303706468850040483874447))

    def test_both_physical_lengths_and_independent_slot_cost(self) -> None:
        # d, h, K, denominator of delta, worlds, slot states, U, I0, physical U, physical I
        rows = (
            (1, 1, 4, 32, 8, 29, 1342336, 439552, 1350832, 443904),
            (1, 2, 6, 12, 24, 232, 175706496, 40614048, 175898088, 40712328),
            (2, 1, 6, 32, 24, 243, 523876167, 125866224, 524612781, 126184392),
        )
        for d, h, k, j, worlds, states, u, i0, online, informed in rows:
            with self.subTest(d=d, h=h, K=k):
                game = case(2, d, h, k, F(1, j))
                self.assertEqual((game["worlds"], game["states"]), (worlds, states))
                self.assertEqual((game["online"], game["informed_zero"]), (u, i0))
                self.assertEqual(game["physical_zero"], u)
                self.assertEqual(
                    (game["physical_positive"], game["informed_positive"]), (online, informed)
                )

    def test_both_first_choices_and_nonintegral_discount(self) -> None:
        for delta, alpha in ((F(1, 32), F(1)), (F(1), F(1)), (F(1, 2), F(1, 2))):
            with self.subTest(delta=delta, alpha=alpha):
                small = one_level(2, 4, delta, alpha)
                full = case(2, 1, 1, 4, delta, alpha)
                for key in ("scale", "online", "informed_zero", "informed_positive"):
                    self.assertEqual(small[key], full[key], key)
                self.assertIsNone(small["first_side"])
        level = one_level(3, 5, F(1))
        self.assertEqual(level["first_side"], 3)
        self.assertEqual(level["online"], 395 * 5**8)
        self.assertEqual(level["informed_zero"], 84 * 5**8)
        self.assertEqual(case(3, 1, 1, 5, F(1))["physical_zero"], level["online"])

    def test_deeper_family_without_physical_solver(self) -> None:
        game = case(2, 3, 1, 8, F(1, 32), physical=False)
        self.assertEqual((game["worlds"], game["states"]), (64, 1967))
        self.assertEqual((game["online"], game["informed_zero"]), (4371333120, 821559296))
