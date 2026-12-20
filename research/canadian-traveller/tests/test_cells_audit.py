"""Small deterministic checks of the independent cell-policy oracle."""

from fractions import Fraction as F
from unittest import TestCase

from checks.cells_audit.compare import Tape, compare, run
from checks.cells_audit.prefix import cutoff, parameters
from checks.cells_audit.reference import Model
from ctp.graph import Graph


class Audit(TestCase):
    def test_tape_rejects_malformed_draws(self):
        for tape in ([], [(1, 0)], [(2, 4)], [(2, -1)], [(2, False)]):
            with self.assertRaises(AssertionError):
                Tape(tape).getrandbits(2)

    def test_impossible_cycle_is_exhausted(self):
        g = Graph(4, [(0, 1, 1), (1, 2, 3), (2, 3, 1), (1, 3, 5)])
        for mode in ("history", "additive", "prefix"):
            stats = compare(g, 0, 3, [2, 3], mode, 56)
            self.assertEqual(stats["no_route"], 1)
            self.assertEqual(stats["nonbridge"], 1)
            self.assertEqual(stats["bridge"], 1)

    def test_all_ternary_states(self):
        stats = run(multigraphs=0, stars=0)
        self.assertEqual(stats["four_vertices"], 3**6)
        for mode in ("history", "additive", "prefix"):
            self.assertEqual(stats[mode], 729)
        self.assertEqual(stats["no_route"] + stats["finished"], 3 * 729)
        self.assertGreater(stats["install"], 0)

    def test_mode_subset_keeps_the_same_earlier_tapes(self):
        stats = run(multigraphs=0, stars=0, modes=("history", "additive"))
        self.assertEqual(stats["draws"], 4385)
        self.assertEqual(stats["attempts"], 1996)
        self.assertEqual(stats["notes"], 3938)
        self.assertNotIn("prefix", stats)

    def test_prefix_pilot_word_and_nonbridge_retry(self):
        graph = Graph(3, [(0, 1, 1), (1, 2, 1), (1, 2, 1)])
        model = Model(graph, 0, 2, (), "prefix", 10)
        self.assertTrue(model.walk({1}))
        widths = [width for width, _ in model.bits.tape]
        self.assertEqual(widths[:3], [2, 1, 80])
        self.assertEqual(widths.count(80), 1)
        self.assertNotIn("record", [row[0] for row in model.notes])

    def test_reference_prefix_scales_at_a_logarithm_boundary(self):
        for exponent, cube, rho in ((14, 26, F(259, 256)), (15, 32, F(260, 256))):
            scale = 1 + F(exponent, 256)
            actual = parameters(1 << exponent)
            self.assertEqual(
                actual, (cube * scale**4, 1 / (2 * scale**4 * rho), 1 / (16 * rho))
            )

    def test_reference_prefix_discount_equality_blocks(self):
        # At N=8, a=(259/256)^2/2 and X=1 at both live prices.
        scale = F(259, 256)
        b = 1 / (2 * scale**4 * F(258, 256))
        high, low = F(7, 8), F(1, 8)
        mark = b * scale**2 / (2 * (high - low))
        for extra, expected in ((0, high), (F(1, 1 << 100), low)):
            records = [(1, high, mark + extra)]
            q, limit = cutoff(8, low, [high, high, low], [0, 2], records)
            self.assertEqual(q, expected)
            self.assertGreater(limit, q)
