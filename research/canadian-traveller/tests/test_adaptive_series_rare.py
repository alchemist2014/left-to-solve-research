"""Rare costs and residual repricing with the public TTSP parameters."""

from fractions import Fraction as F
from math import ceil
from unittest import TestCase

from checks.adaptive_series import _Tape, replay_one
from checks.series_cases import example
from ctp.adaptive_series import navigate
from ctp.sim import World


class RareCosts(TestCase):
    def records(self, spec, tape):
        """Read the raw online observations for the independent price checks."""
        root, graph, table = example(spec)
        world = World(graph, root.s, root.t, root.w.hidden)
        words = _Tape(0, tape)
        navigate(
            graph,
            root.s,
            root.t,
            world.attempt,
            expression=table,
            bitsource=words,
            notes=world.notes,
        )
        words.check()
        return [event[2:] for event in world.notes if event[0] == "record"]

    def test_mark_hides_the_cheaper_approach(self):
        # K=1024, B=4. The first mark cuts off the 70 approach. The open
        # 101 branch is the witness, after the entire shared suffix interval.
        branch = ("S", ("P", 108, 70), ("P", -30, -31, 32))
        spec = ("P", branch, 101, *([10000] * 1017))
        tape = [(4, 15), (1, 0), (1, 0)] + [(40, 0)] * 4
        result = replay_one(spec, 0, tape=tape)
        self.assertEqual(result["premium"], 1)
        self.assertEqual(result["cost"], 2 * (70 + 108) + 140)
        self.assertEqual(result["tail"], 0)

        first, second = self.records(spec, tape)
        cap = 100 * F(17, 16) ** 15
        size = 1 << 40
        self.assertEqual(first, (100, 1, F(1, size), False, True))
        # H=100, q=139. The hidden excess u-r exceeds the tolerance J.
        self.assertGreater(108 - 70, cap / 16)
        p = F(ceil(size * 88 / (108 + cap / 16)), size)
        observed = 31 + (2 * p - p**2) * 108
        self.assertEqual(second, (observed, p, F(1, size), False, True))
        self.assertGreater(observed, 31 + 70)

    def test_exposed_suffix_has_a_positive_correction_without_a_detour(self):
        # K=3125, B=5, Q=125. The unused prefix would saturate, so its
        # enclosing suffix is exposed even on the first regular departure.
        potential = ("S", ("P", *([-1] * 125), 2), 1000000)
        branch = ("S", ("P", 500000, potential), ("P", -500000, 500001))
        spec = ("P", branch, 1000000, *([10000000] * 2993))
        tape = [(5, 0), (1, 0), (1, 0)] + [(47, 0)] * 2
        result = replay_one(spec, 0, tape=tape)
        self.assertEqual(result["exposed exception"], 1)
        self.assertEqual(result["activations"], 0)
        self.assertEqual(result["premium"], 0)
        self.assertEqual(result["cost"], 2000000)

        # T=D=1000000, u=r=g=500000, hT=40000 < g/B=100000.
        size = 1 << 47
        p = F(ceil(F(size * 104, 40000)), size)
        share = F(4 * 104 * (5 + 1), 500000) + F(2, size)
        observed = 500000 * (1 + 2 * p - p**2)
        self.assertEqual(
            self.records(spec, tape), [(observed, p, F(1, size), False, True)]
        )
        self.assertGreater(observed, 500000 * (1 + share))

    def test_missed_pass_share_with_physical_backtracking(self):
        # The active crossing grows to 14. The caller pays a failed
        # two-unit approach at r+g=24+3, beyond G=105/4.
        prefix = ("P", *([-1] * 8), -2, 14)
        branch = ("S", ("S", prefix, 10), ("P", ("S", 2, -1), 4))
        spec = ("P", branch, 18, *([10000000] * 16))
        tape = [(2, 1), (1, 0)] + [(20, 0)] * 16 + [(1, 0), (20, 0), (20, 0)]
        result = replay_one(spec, 0, tape=tape)
        self.assertEqual(result["pass deficit"], 1)
        self.assertEqual(result["pass failures"], 1)
        self.assertEqual(result["record tuples"], 9)
        self.assertEqual(result["cost"], 14 + 10 + 2 * 2 + 4)

    def test_inner_price_rises_before_coverage(self):
        # The prefix's own price stays at 1. Its inner search exhausts at
        # the first cap. Using the old inner price 10 would give 11 < q=20.
        branch = ("S", ("P", *([-1] * 8), 1), ("P", -10, 34))
        spec = ("P", branch, ("S", 19, -1), *([10**8] * 18))
        tape = [(2, 2), (1, 0), (1, 0)] + [(20, 0)] * 16
        tape += [(width, 0) for width in (1, 20, 20, 1, 1, 20, 20, 1)]
        result = replay_one(spec, 0, tape=tape)
        self.assertEqual(result["inner calls"], 2)
        self.assertEqual(result["obsolete bound exceeded"], 1)
        self.assertEqual(result["changed bound in use"], 1)
        self.assertEqual(result["residual bound checked"], 1)
        self.assertEqual(result["cost"], 2 + 2 * 19 + 35)
