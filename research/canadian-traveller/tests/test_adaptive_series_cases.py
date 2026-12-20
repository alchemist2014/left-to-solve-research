"""Two physical simulators must give the same moves, price, and bit consumption."""

from fractions import Fraction as F
from unittest import TestCase

from checks.adaptive_series import replay_one, parameters_match
from ctp.adaptive_series import _Settings


class Coupling(TestCase):
    def test_arithmetic(self):
        for k in (31, 32, 241, 242, 243, 32767, 32768, 10**6, 10**8):
            self.assertTrue(parameters_match(k))

    def test_opening_bound_really_must_change(self):
        spec = (
            "P",
            ("P", ("S", ("P", *([-1] * 8), -2, 25), 10), ("S", 19, -1)),
            *([10**8] * 18),
        )
        widths = [2, 1, 1] + [20] * 16 + [1, 20, 20, 1, 1, 20, 20, 1]
        tape = [(w, {2: 2, 1: 0, 20: (1 << 20) - 1}[w]) for w in widths]
        result = replay_one(spec, 0, bound=31, tape=tape)
        self.assertEqual(result["caps"], 2)
        self.assertEqual(result["active calls"], 2)
        self.assertEqual(result["cost"], 73)
        self.assertEqual(result["draws"], len(tape))
        self.assertEqual(result["obsolete bound exceeded"], 1)
        self.assertEqual(result["residual bound checked"], 1)
        self.assertEqual(result["repeated active calls"], 1)
        with self.assertRaises(AssertionError):
            replay_one(spec, 0, bound=31, tape=tape[:-1])
        with self.assertRaises(AssertionError):
            replay_one(spec, 0, bound=31, tape=tape + [(1, 0)])
        with self.assertRaises(AssertionError):
            replay_one(spec, 0, bound=31, tape=[(5, 2), *tape[1:]])

    def test_coupled_tail_and_empty_caps(self):
        spec = (
            "P",
            ("S", ("P", *([-15] * 16), 23, -15), ("P", -1, 9)),
            *([10**8] * 11),
        )
        words = (
            [(2, 2), (1, 0), (1, 0)]
            + [(20, 0)] * 34
            + [(20, (1 << 20) - 1), (20, 0), (1, 0), (1, 0)]
        )
        result = replay_one(spec, 0, tape=words)
        self.assertEqual(result["tail return"], 1)
        self.assertEqual(result["cost"], 78)
        spec = ("P", -1, 1 << 120, *([1 << 125] * 29))
        result = replay_one(spec, 0, tape=[(i, 0) for i in [2, 1, 20, 20, 1]])
        self.assertEqual(result["caps"], 95)
        self.assertEqual(result["empty caps"], 93)
        self.assertEqual(result["cost"], 1 << 120)

    def test_five_edges_under_a_forced_quota(self):
        spec = ("P", ("S", ("P", -1, -2, 25), 10), -20)
        widths = [2, 1, 20, 20, 1, 20, 20, 1, 20, 20, 1]
        words = [(w, {1: 0, 2: 2, 20: (1 << 20) - 1}[w]) for w in widths]
        cfg = _Settings(2, 1, 48, 20, 2, F(1))
        result = replay_one(spec, 0, settings=cfg, tape=words)
        self.assertEqual(result["obsolete bound exceeded"], 1)
        self.assertEqual(result["cost"], 35)
        self.assertEqual(result["record tuples"], 3)
        self.assertEqual(result["leaf orders"], 5)

    def test_nested_and_small_controls(self):
        cfg = _Settings(3, 1, 2, 12, 3, F(1))
        self.assertIsNone(replay_one(("S", -1, -2), 0, settings=cfg))
        spec = ("S", ("P", -1, ("S", 2, ("P", -2, 4))), ("P", -4, 5), 6, ("P", -2, 3))
        for seed in range(24):
            with self.subTest(seed=seed):
                result = replay_one(spec, seed, settings=cfg)
                self.assertGreaterEqual(result["cost"], 20)
                self.assertEqual(result["direct failures"], 4)
                self.assertEqual(result["activations"], 4)
                self.assertGreaterEqual(result["inner calls"], 2)
