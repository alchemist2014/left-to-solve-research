"""Independent small expectations and negative controls for the walk checker."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
import unittest
from unittest.mock import patch

from checks.short import expected, phase_distribution
from ctp.graph import Graph
from ctp.short import ShortTraveller, run
from ctp.sim import World, audit
from tests.test_short import Tape, diamond


class ShortCheck(unittest.TestCase):
    def check_mean(self, g, s, t, blocked, want, phases, histories, early, exhausted):
        mean, stats = expected(g, s, t, blocked)
        self.assertIsInstance(mean, F)
        self.assertEqual(mean, want)
        self.assertIsInstance(stats, Counter)
        self.assertEqual((stats["phases"], stats["walks"], stats["with_history"],
                          stats["early_successes"], stats["exhaustions"]),
                         (phases, 3*phases, histories, early, exhausted))

    def test_unequal_order_masses_and_knowledge(self):
        g = diamond(7, 7)
        rows = tuple(phase_distribution(g, 0, 3, {1}, 8, 8))
        self.assertEqual(rows, ((F(1, 4), True, 22, frozenset({1})),
                                (F(1, 4), True, 8, frozenset()),
                                (F(1, 2), True, 22, frozenset({1}))))
        for mass, _, _, known in rows:
            self.assertIsInstance(mass, F)
            self.assertIsInstance(known, frozenset)
        self.check_mean(g, 0, 3, {1}, F(37, 2), 2, 0, 0, 0)

    def test_exhaustion_and_merged_history_at_coverage(self):
        g = diamond(31, 32)
        marks = frozenset({1})
        for cap, known, ok, cost in ((32, frozenset(), False, 62),
                                     (F(1089, 32), marks, True, 33)):
            rows = tuple(phase_distribution(g, 0, 3, marks, cap, 33, known=known))
            self.assertEqual(rows, tuple((p, ok, cost, marks) for p in (F(1, 4), F(1, 4), F(1, 2))))
        self.check_mean(g, 0, 3, marks, F(349, 4), 3, 1, 0, 3)

    def test_distinct_histories_survive_empty_scales(self):
        # From 2 the first failed edge is 3. From 1 the first failure is 1
        # and it also prevents reaching 3 via 2. Only right pays both rewinds.
        g = Graph(4, [(0, 1, 14), (1, 3, 1), (0, 2, 13), (2, 1, 1), (0, 3, 18)])
        rows = phase_distribution(g, 0, 3, {1, 3}, 15, 18)
        self.assertEqual([(cost, known) for _, _, cost, known in rows],
                         [(28, {1}), (54, {1, 3}), (28, {1})])
        self.check_mean(g, 0, 3, {1, 3}, F(105, 2), 6, 4, 0, 6)

    def test_early_arrival_does_not_propagate_to_next_cap(self):
        g = Graph(3, [(0, 1, 6), (1, 2, 1), (1, 2, 5)])
        self.check_mean(g, 0, 2, {1}, 11, 2, 0, 6, 0)

    def test_zero_length_and_unreachable(self):
        g = Graph(2, [(0, 1, 3)])
        self.check_mean(g, 0, 0, {0}, 0, 0, 0, 0, 0)
        with self.assertRaises(ValueError):
            expected(g, 0, 1, {0})

    def test_reject_invalid_history_and_repeated_observation(self):
        g = Graph(2, [(0, 1, 1), (0, 1, 2)])
        with self.assertRaises((ValueError, AssertionError)):
            phase_distribution(g, 0, 1, set(), 2, 1, known=frozenset({0}))

        def repeat(traveller, cap, order):
            traveller.attempt(0)
            traveller.known.add(0)
            traveller.attempt(0)
            return False

        with patch.object(ShortTraveller, "phase", repeat):
            with self.assertRaises((ValueError, AssertionError)):
                phase_distribution(g, 0, 1, {0}, 1, 2)

    def test_all_triangles_against_physical_bit_tapes(self):
        # Each of three possible roads is absent, open or closed at weight 1 or 5.
        # A feasible pair has at most one false simple route before coverage.
        # Giving all four continuations equal weight also counts the unused ones
        # when the first phase arrives. The checker expands only active phases.
        assignments = feasible = 0
        for word in product((0, 1, -1, 5, -5), repeat=3):
            assignments += 1
            roads, edges, blocked = {}, [], set()
            for (u, v), length in zip(combinations(range(3), 2), word):
                if length > 0:
                    roads[u, v] = roads[v, u] = length
                if length < 0:
                    blocked.add(len(edges))
                if length:
                    edges.append((u, v, abs(length)))
            g = Graph(3, edges)
            for s, t, mid in permutations(range(3)):
                opt = min(roads.get((s, t), 11),
                          roads.get((s, mid), 11) + roads.get((mid, t), 11))
                if opt > 10:
                    continue
                feasible += 1
                total = 0
                for draws in product(range(2), range(4), range(4)):
                    world = World(g, s, t, blocked)
                    run(g, s, t, world.attempt, bitsource=Tape(*draws))
                    total += audit(g, s, t, blocked, world.log)
                mean, _ = expected(g, s, t, blocked)
                self.assertEqual(mean, F(total, 32), (word, s, t))
                self.assertLessEqual(opt, mean)
                self.assertLessEqual(mean, (F(2145, 2048) + F(65, 33)*len(blocked))*opt)
        self.assertEqual((assignments, feasible), (125, 372))
