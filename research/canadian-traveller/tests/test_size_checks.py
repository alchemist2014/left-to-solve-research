"""Small exact checks of the counting and parameter arguments in size.tex."""

from fractions import Fraction as F
from pathlib import Path
import subprocess
import os
import sys
import unittest


class VerificationMode(unittest.TestCase):
    def test_optimized_runs_reject_disabled_assertions_before_reporting(self) -> None:
        for name in (
            "lower",
            "parameters",
            "posterior",
            "orders",
            "pilot",
            "walk",
            "positive",
            "cyclic",
            "cyclic_nested",
            "cyclic_value",
        ):
            root = Path(__file__).resolve().parents[1]
            script = root / "checks" / "size" / f"verify_{name}.py"
            self.assertTrue(script.is_file())
            with self.subTest(direct=name):
                result = subprocess.run(
                    [sys.executable, "-B", "-O", str(script)],
                    cwd=root,
                    env=dict(os.environ, PYTHONPATH=str(root)),
                    capture_output=True,
                    text=True,
                    timeout=10,
                )
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("RuntimeError", result.stderr)
                self.assertEqual(result.stdout, "")
            with self.subTest(module=name):
                result = subprocess.run(
                    [sys.executable, "-B", "-O", "-m", f"checks.size.verify_{name}"],
                    cwd=Path(__file__).resolve().parents[1],
                    capture_output=True,
                    text=True,
                    timeout=10,
                )
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("RuntimeError", result.stderr)
                self.assertEqual(result.stdout, "")


@unittest.skipUnless(__debug__, "proof verification requires assertions")
class SizeChecks(unittest.TestCase):
    def test_exact_roots_and_adjacent_feasibility_boundaries(self) -> None:
        from checks.size.verify_parameters import lower, root

        self.assertEqual(lower(2**1200, 1, 256), 1)
        self.assertEqual(root(0, 5), 0)
        for degree in (2, 3, 5):
            n = 2**119 + 1
            for offset in (-1, 0, 1):
                self.assertEqual(root(n**degree + offset, degree), n - int(offset < 0))
        d, h = 7, 3
        k, spread = 32768 * d**3 * h**5, 256 * d**2 * h**3
        self.assertEqual(lower(k - 1, d, None), d * (h - 1))
        self.assertEqual(lower(k, d, None), d * h)
        self.assertEqual(lower(k, d, F(spread) - F(1, 2**91)), d * (h - 1))
        self.assertEqual(lower(k, d, F(spread)), d * h)

    def test_all_four_price_ranges_and_no_cap(self) -> None:
        from checks.size.verify_parameters import check

        # K=2^20 and a=32 give the three breakpoints 1, 1024 and 8192.
        for x, expected in (
            (F(0), 0),
            (F(1, 2), F(1, 2**30)),
            (F(1), 1),
            (F(1024), 2**150),
            (F(2048), 2**160),
            (F(8192), 2**180),
            (F(8193), 2**180),
            (None, 2**180),
        ):
            with self.subTest(x=x):
                self.assertEqual(check(2**20, F(32), x), expected)
        # A huge formal route budget must never be expanded to N**d.
        self.assertEqual(check(2**120, F(2**70), None), 2**1200)

    def test_compounded_error_coefficients_fit_the_omission_and_variance_budgets(self) -> None:
        from checks.size.verify_parameters import verify

        report = verify()
        self.assertEqual((report["lower_capped"], report["lower_uncapped"]), (7752, 867))
        self.assertEqual((report["uniform_capped"], report["uniform_uncapped"]), (1960, 140))
        coeff = {key: F(value) for key, value in report["coefficients"].items()}
        self.assertLess(coeff["risk"], F(1, 2**20))
        self.assertLess(coeff["direct"] + coeff["pilot"], F(1, 2**18))
        self.assertLess(coeff["omission"], F(1, 8))

    def test_likelihoods_include_collapsed_and_unavailable_alternatives(self) -> None:
        from checks.size.verify_posterior import exhaustive_states

        self.assertEqual(exhaustive_states(3, 4), (512, 1920))

    def test_paying_trials_and_multilevel_jumps_are_different_events(self) -> None:
        from checks.size.verify_posterior import trials

        for rule, prefixes, paying, jumps in (
            ("sides", 62, 0, 0),
            ("final", 26, 16, 8),
            ("adaptive", 46, 12, 6),
        ):
            with self.subTest(rule=rule):
                row = trials(2, 2, 2, rule)
                self.assertEqual((row["draws"], row["prefixes"]), (16, prefixes))
                self.assertEqual((row["paying"], row["jumps"], row["poor"]), (paying, jumps, 0))
        # This adaptive rule revisits earlier sides of an already collapsed comb.
        row = trials(3, 3, 2, "adaptive")
        self.assertEqual((row["prefixes"], row["paying"], row["jumps"]), (2040, 1274, 216))
        # One eighth of the draws leave the active comb until last.
        row = trials(8, 2, 1, "final")
        self.assertEqual((row["draws"], row["poor"], row["paying"]), (1024, 128, 3584))

        # With 14 combs, two left is already poor. Exclude the single remaining
        # alternative trial there, even though the draw can pay at earlier prefixes.
        row = trials(14, 1, 1, "final")
        self.assertEqual((row["poor"], row["alternative_trials"], row["paying"]), (2, 91, 90))

    def test_sentinel_and_before_last_leaf_cuts(self) -> None:
        from checks.size.verify_orders import check_cuts, check_moment

        # No qualifying closures leave just the sentinel with nine exterior bits.
        self.assertEqual(check_cuts((-1,) * 9, False, 100), (512, 22, 0, 0))
        self.assertEqual(check_moment((-1,) * 9), (0, 0))
        # One strict descendant gives two subsets on each of 512 orders.
        self.assertEqual(check_moment((1, 1) + (-1,) * 7), (4, 1024))
        # These prices force nontrivial internal cuts, including correlated comparisons.
        q = (2, 1, 0, -1, 0, -1, -2, 3, 1)
        self.assertEqual(check_cuts(q, False, 100), (1640, 22, 24, 33536))
        self.assertEqual(check_cuts(q, True, 2), (1192, 22, 14, 19584))
        self.assertEqual(check_moment(q), (16, 5120))

    def test_veto_witness_to_the_right_and_strict_threshold(self) -> None:
        from checks.size.verify_pilot import threshold, veto

        # Only the final record at position 4 can witness a veto at position 1.
        m = (40, 46, 57)
        self.assertTrue(veto(m, 1, 60, 8))
        self.assertFalse(veto(m, 1, 60, 9))
        self.assertFalse(veto(m, 0, 60, 1))
        self.assertTrue(veto((40, 46, 46), 3, 60, 300))
        for c in (4, 8, 9):
            self.assertTrue(threshold(m, 60, c))
        self.assertFalse(threshold(m, 60, 28))
        self.assertTrue(threshold(m, 53, 2**130))
