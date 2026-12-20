"""Rational regression checks for the selective policy's two analytic bounds."""

import json
import subprocess
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

from checks.selective import pairs, params as prm, static
from ctp import select_rules as policy


class CertificateTests(unittest.TestCase):
    def test_numeric_instances_agree_with_the_implementations(self):
        n = prm.N
        self.assertEqual((policy.N, 2**policy.SHIFT_BITS), (n, prm.MESH))
        self.assertEqual(
            (policy.P, policy.Q, policy.RESERVE, policy.Z),
            (prm.P, prm.QTAIL, prm.R, prm.Z),
        )
        self.assertEqual(F(policy.SIGMA, n), prm.SIG)
        for active, c, h, m, _, j, a in prm.MODES:
            r = policy.Rules(active)
            self.assertEqual(
                (r.c, r.H, r.split_count, r.chain_count, r.A), (c, h, n * m, n * j, a)
            )
        self.assertEqual(
            (policy.RESTART, policy.ENABLE), (static.ETA * n, static.BETA * n)
        )
        self.assertEqual(
            (policy.PUBLIC_RESTART, policy.PUBLIC_PHASE, policy.PUBLIC_ENABLE),
            (pairs.RESTART * n, pairs.PHASE * n, pairs.BETA * n),
        )
        self.assertEqual(tuple(pairs.WEIGHTS), tuple(policy.WEIGHTS))
        self.assertEqual(tuple(pairs.THRESHOLDS), tuple(policy.THRESHOLDS))

    def test_certifier_cannot_accept_invalid_induction_or_integration_cells(self):
        cls = static.Price(static.BETA)
        with self.assertRaises(ArithmeticError):
            cls.bounds(prm.P, F(".9"), prm.P, F(1))
        with self.assertRaises(ArithmeticError):
            static.integral(F(2), F(4), F(2))
        with self.assertRaises(ArithmeticError):
            static.prove(cls, static.ETA, F(1))
        with self.assertRaises(ArithmeticError):
            pairs.check(319)
        with self.assertRaises(ArithmeticError):
            prm.mode_checks((False, F(".4"), *prm.MODES[0][2:]))

    def test_independent_rational_series_and_truncated_integrals(self):
        for t in [F(1), 1 / prm.Z, 1 / prm.P, F(7, 2)]:
            # Different series, with a geometric upper tail.
            z = 1 - 1 / t
            left = sum(z**i / i for i in range(1, 181))
            right = left + z**181 / 181 / (1 - z)
            for low, upper in (static.logs(t), prm.log_bracket(t)):
                self.assertLessEqual(low, left)
                self.assertGreaterEqual(upper, right)
        self.assertEqual(static.integral(F(1), F(0), F(1)), 0)
        self.assertEqual(static.integral(F(1, 2), F(1), F(1)), 0)

    def test_diagonal_intersections_and_close_threshold(self):
        cls = static.Price(static.BETA)
        left, r, b, t = map(F, (".75", ".81", ".76", ".85"))
        actual = {(x, y) for _, x, y in cls.bounds(left, r, b, t)}
        self.assertEqual(actual, {(left, b), (left, t), (b, b), (r, r), (r, t)})
        self.assertEqual(static.GAP, F(".067"))
        gap = static.GAP
        u = F(".8")
        normal = cls.bounds(u, u, u + gap, u + gap)[0][0]
        distant = cls.bounds(u, u, u + gap + F(1, 2**60), u + gap + F(1, 2**60))[0][0]
        self.assertGreater(normal, distant)

    def test_linear_pieces_before_taking_positive_parts(self):
        # Twice the selective increase. Because each piece is homogeneous
        # and linear in v,x,y, checking a basis verifies its coefficients.
        for beta in (static.BETA, pairs.BETA):
            cls = static.Price(beta)
            m, n, g = prm.M1, prm.NOUT, cls.g
            for v, x, y in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
                common = n * (cls.D0 * v - x - y)
                marked = 2 * (g + n * (1 - g)) * v - m * (v + y)
                below = marked - 2 * (1 - m) * g * v
                above = marked - (1 - m) * (x + y)
                self.assertEqual(below, m * (cls.Y * v - y))
                self.assertEqual(above, cls.K * v - (1 - m) * x - y)
                self.assertEqual(
                    above - common, cls.K1 * v - (1 - m - n) * x - (1 - n) * y
                )
                self.assertEqual(below - common, -cls.K2 * v + n * x - (m - n) * y)
                high = 2 * (x + n * (v - x)) - m * (v + y) - (1 - m) * (x + y)
                self.assertEqual(
                    high, 2 * prm.AA * (v - y) - (1 - 2 * prm.AA) * (y - x)
                )

            v, x, y = map(F, (".99", ".88", ".93"))
            gate = v - max(F(0), cls.D0 * v - x - y) / 2
            excess = (
                g * v
                + n * (gate - g * v)
                - m * (v + y) / 2
                - (1 - m) * max(g * v, (x + y) / 2)
            )
            self.assertGreater(excess, F(".0019"))
            self.assertEqual(
                2 * excess,
                min(cls.K * v - (1 - m) * x - y, m * (cls.Y * v - y))
                - n * max(F(0), cls.D0 * v - x - y),
            )

    def test_jumps_in_all_105_tail_prices(self):
        delta = F(1, 2**100)
        p = prm.P
        sample = {
            (F(0), F(0)),
            (F(0), p),
            (p, F(0)),
            (F(2227, 2500), F(1645753, 2013250)),
        }
        for a in pairs.THRESHOLDS:
            u = (1 + a) / 2
            for eps in (F(0), -delta, delta):
                sample.update(
                    [
                        (p * a + eps, p),
                        (a + eps, p),
                        (u, prm.C0 * u / a + eps),
                        (u, p * u / a + eps),
                    ]
                )

        for u, w in sorted(sample):
            self.assertEqual(pairs.dynamic(u, w), pairs.direct(u, w), (u, w))
        a = pairs.THRESHOLDS[40]
        self.assertGreater(pairs.dynamic(a, p), pairs.dynamic(a + delta, p))

    def test_full_static_replay_under_optimized_python(self):
        result = subprocess.run(
            [sys.executable, "-BO", "-m", "checks.selective", "--static"],
            cwd=Path(__file__).resolve().parents[1],
            check=True,
            capture_output=True,
            text=True,
        )
        evidence = json.loads(result.stdout)
        proof = evidence["count_free"]
        self.assertEqual(
            (proof["boxes"], proof["leaves"], proof["depth"]), (300, 225, 8)
        )
        self.assertEqual(proof["at"], ["52777/64000", "11999/12800"])
        self.assertEqual(proof["large_upper"], "1.634394887224")
        self.assertEqual(proof["small_upper"], "1.634394011339")
        self.assertEqual(proof["additive_upper"], "1.147992707114")
        fail = subprocess.run(
            [
                sys.executable,
                "-BO",
                "-c",
                "from checks.selective import static as s; s.prove(s.Price(s.BETA),s.ETA,s.Q(1))",
            ],
            cwd=Path(__file__).resolve().parents[1],
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(fail.returncode, 0)
        self.assertIn("ArithmeticError", fail.stderr)
