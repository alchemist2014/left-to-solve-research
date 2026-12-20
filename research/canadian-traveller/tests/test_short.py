"""Physical walks and the public bit schedule of the quarter-radius strategy."""
from fractions import Fraction as F
from itertools import product
import unittest

from ctp.graph import Graph
from ctp.short import H, ORDERS, RATIO, ShortTraveller, run
from ctp.sim import World, audit, replay, simulate


class Tape:
    def __init__(self, *values):
        self.values = iter(values)
        self.widths = []

    def getrandbits(self, width):
        self.widths.append(width)
        return next(self.values)


def diamond(a, b):
    return Graph(4, [(0, 1, a), (1, 3, 1), (0, 2, b), (2, 3, 1)])


class ShortPhase(unittest.TestCase):
    def walk(self, graph, s, t, blocked, cap, order, length, edges):
        world = World(graph, s, t, blocked)
        tr = ShortTraveller(graph, s, t, world.attempt, notes=world.notes)
        self.assertTrue(tr.phase(cap, order))
        self.assertEqual((tr.pos, world.position, world.length), (t, t, length))
        self.assertEqual(world.log, [(e, e not in blocked) for e in edges])
        self.assertEqual(tr.known, blocked.intersection(edges))
        self.assertEqual(audit(graph, s, t, blocked, world.log), length)
        self.assertEqual(world.notes[0], ("phase", cap, order))
        self.assertEqual(world.notes[-1], ("reached", t))
        return world.notes[1:-1]

    def test_prefix_rewind_and_carry(self):
        graph = Graph(3, [(0, 1, 3), (1, 2, 5), (0, 2, 9)])
        world = World(graph, 0, 2, {1})
        tr = ShortTraveller(graph, 0, 2, world.attempt, notes=world.notes)
        self.assertFalse(tr.phase(8 - F(1, 2**120), "right"))
        self.assertEqual(world.log, [])
        self.assertFalse(tr.phase(8, "left"))
        self.assertEqual((tr.pos, world.position, tr.known, world.length), (0, 0, {1}, 6))
        self.assertEqual(world.log, [(0, True), (1, False), (0, True)])
        self.assertEqual(world.notes[-2:], [("prefix", 2, 1), ("exhausted", 0)])
        self.assertTrue(tr.phase(9, "exit"))
        self.assertEqual(audit(graph, 0, 2, {1}, world.log), 15)
        with self.assertRaises(ValueError):
            tr.phase(10, "left")

    def test_retry_uses_independently_floored_three_quarters(self):
        g = Graph(3, [(0, 1, 6), (1, 2, 1), (1, 2, 5)])
        notes = self.walk(g, 0, 2, {1}, 7, "left", 11, [0, 1, 2])
        self.assertEqual(notes, [("entry", 1, 6, 1), ("direct", 1, 1), ("retry", 1)])

    def test_two_marks_one_late_trip(self):
        g = Graph(6, [(5, 1, 61), (5, 2, 61), (1, 3, 1), (3, 0, 1),
                      (1, 4, 1), (4, 2, 1), (2, 0, 14)])
        notes = self.walk(g, 5, 0, {3, 5}, 80, "exit", 201, [0, 2, 3, 2, 4, 5, 4, 0, 1, 6])
        self.assertEqual(notes, [("entry", 1, 61, 2), ("direct", 1, 3), ("retry", 1),
                                 ("extra", 1, 5), ("late", 1), ("entry", 2, 61, 14)])
        self.walk(g, 5, 0, {3, 5}, 80, "right", 75, [1, 5, 6])

    def test_exit_uses_visible_failure_count_before_depth(self):
        # After the late trip from 1, vertex 2 has two known cuts at depth 2.
        # Vertex 4 has one known cut at depth 3. Both have 15-unit suffixes.
        g = Graph(8, [(7, 1, 61), (7, 2, 61), (7, 4, 61), (1, 0, 1),
                      (2, 3, 1), (3, 0, 1), (4, 5, 1), (5, 6, 1), (6, 0, 1),
                      (2, 0, 15), (4, 0, 15), (1, 2, 46), (1, 3, 48), (1, 4, 47)])
        notes = self.walk(g, 7, 0, {3, 4, 5, 6}, 80, "exit", 480,
                          [0, 3, 11, 4, 11, 12, 5, 12, 13, 6, 13, 0, 1, 9])
        self.assertEqual(notes[-2:], [("late", 1), ("entry", 2, 61, 15)])

    def test_exit_minimum_includes_ineligible_vertices_of_frozen_tree(self):
        # After 4-0 fails, 5 is cheapest in the component but has no prefix.
        # Its frozen path meets 3 before 4, so 3 wins over the cheaper entry 2.
        g = Graph(7, [(6, 1, 61), (6, 2, 61), (6, 3, 61), (1, 0, 1),
                      (1, 4, 55), (4, 0, 1), (2, 4, 3), (3, 4, 3),
                      (3, 5, 4), (5, 0, 10), (2, 0, 12)])
        notes = self.walk(g, 6, 0, {3, 5}, 80, "exit", 307, [0, 3, 4, 5, 4, 0, 2, 8, 9])
        self.assertEqual(notes[-1], ("entry", 3, 61, 14))

    def test_empty_prefix_and_arrival_inside_prefix(self):
        g = Graph(2, [(0, 1, 1)])
        notes = self.walk(g, 0, 1, set(), 4, "right", 1, [0])
        self.assertEqual(notes, [("entry", 0, 0, 1)])
        g = Graph(3, [(0, 1, 4), (1, 2, 1)])
        notes = self.walk(g, 0, 1, {1}, 8, "right", 4, [0])
        self.assertEqual(notes, [("entry", 2, 5, 1)])

    def test_reject_bad_inputs_before_walking(self):
        tr = ShortTraveller(Graph(2, [(0, 1, 1)]), 0, 1, self.fail)
        for cap in (None, "", True, 1.0, 0, -1, F(-1, 3)):
            with self.subTest(cap=cap), self.assertRaises(ValueError):
                tr.phase(cap, "left")
        for order in (None, "", "EXIT", "←", 1):
            with self.subTest(order=order), self.assertRaises(ValueError):
                tr.phase(1, order)


class ShortRun(unittest.TestCase):
    def test_exact_offset_and_order_draws(self):
        self.assertEqual((H, RATIO), (F(33, 32), F(1089, 1024)))
        orders = ("left", "right", "exit", "exit")
        self.assertEqual(ORDERS, orders)
        g = diamond(31, 32)
        for j, first, second in product(range(2), range(4), range(4)):
            world = World(g, 0, 3, {1})
            bits = Tape(j, first, second)
            run(g, 0, 3, world.attempt, bitsource=bits, notes=world.notes)
            phases = [note for note in world.notes if note[0] == "phase"]
            want = [("phase", 32 + j, orders[first])]
            if j == 0:
                want.append(("phase", F(1089, 32), orders[second]))
            self.assertEqual(phases, want)
            self.assertEqual(bits.widths, [1, 2] if j else [1, 2, 2])
            self.assertEqual(audit(g, 0, 3, {1}, world.log), 33 if j and first == 1 else 95)

    def test_skips_empty_scales_without_redrawing_offset(self):
        g = Graph(3, [(0, 1, 1), (1, 2, 2), (0, 2, 100)])
        world, bits = World(g, 0, 2, {1}), Tape(1, 0, 3)
        run(g, 0, 2, world.attempt, bitsource=bits, notes=world.notes)
        cap = F(99, 32)
        while cap < 100:
            cap *= F(1089, 1024)
        self.assertEqual(bits.widths, [1, 2, 2])
        self.assertEqual([v for v in world.notes if v[0] == "phase"],
                         [("phase", F(99, 32), "left"), ("phase", cap, "exit")])
        self.assertEqual(audit(g, 0, 2, {1}, world.log), 102)

    def test_fractional_parallel_routes_and_hidden_edges(self):
        g = Graph(3, [(0, 1, F(1, 3)), (0, 1, F(3, 4)), (1, 2, 2), (1, 1, 1)])
        for seed in range(8):
            w = simulate(g, 0, 2, {0}, seed, strategy=run)
            self.assertEqual(F(audit(g, 0, 2, {0}, w.log), g.scale), F(11, 4))
            replay(g, 0, 2, w.log, seed, strategy=run)
            self.assertEqual(simulate(g, 0, 2, {0, 3}, seed, strategy=run).log, w.log)

    def test_trivial_and_unreachable(self):
        g = Graph(2, [])
        self.assertTrue(ShortTraveller(g, 0, 0, self.fail).phase(1, "left"))
        run(g, 0, 0, self.fail, bitsource=Tape())
        for graph, failed in ((g, set()), (Graph(2, [(0, 1, 1)]), {0})):
            with self.assertRaisesRegex(ValueError, "route"):
                simulate(graph, 0, 1, failed, 1, strategy=run)

    def test_long_path_and_large_integer_lengths(self):
        n = 10_001
        w = 1 << 1100
        g = Graph(n, [(i, i+1, w) for i in range(n-1)])
        world = simulate(g, 0, n-1, set(), 3, strategy=run)
        self.assertEqual(audit(g, 0, n-1, set(), world.log), (n-1)*w)
