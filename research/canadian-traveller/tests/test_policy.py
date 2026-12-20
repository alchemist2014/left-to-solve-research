"""Adversarial checks for physical walks, cost accounting, and information use."""
from fractions import Fraction
import unittest

from ctp.graph import Graph, shortest
from ctp.policy import Traveller
from ctp.schedule import grid, mode, shift
from ctp.sim import World, simulate, audit, replay


class TestRouting(unittest.TestCase):
    # t, x, z, b, c, s, w
    first_pair = [(5, 1, 60), (5, 2, 60), (1, 3, 1), (3, 0, 1),
                  (1, 4, 1), (4, 2, 1), (2, 0, 14)]
    # t, x, z, b, y, w, s
    second_pair = [(6, 3, 50), (6, 1, 60), (6, 2, 60), (3, 0, 1),
                   (3, 4, 4), (4, 1, 2), (4, 2, 1), (3, 5, 10),
                   (5, 0, 2), (2, 0, 13)]

    def check_phase(self, n, edges, s, blocked, order, length, expected, cap=80):
        g = Graph(n, edges)
        w = World(g, s, 0, blocked)
        tr = Traveller(g, s, 0, w.attempt)
        result = tr.phase(Fraction(cap), order)
        self.assertTrue(result)
        self.assertEqual(w.position, 0)
        self.assertEqual(w.length, length)
        self.assertEqual([a.edge for a in w.log if not a.open], expected)
        self.assertEqual(tr.known, set(expected))
        self.assertEqual(audit(g, s, 0, blocked, w.log), length)
        return w.log

    def test_late_ancestor_pair(self):
        self.check_phase(6, self.first_pair, 5, {3, 5}, 'exit', 198, [3, 5])

    def test_third_failure_forms_pair(self):
        edges = self.first_pair + [(3, 6, 10), (6, 0, 2)]
        for order in ('exit', 'left'):
            self.check_phase(7, edges, 5, {3, 5, 8}, order, 220, [3, 8, 5])
        self.check_phase(7, edges, 5, {3, 5, 8}, 'right', 74, [5])

    def test_deadline_and_minimum_exit(self):
        # After b-t fails at the inclusive 50-unit deadline, ordinary s-x costs
        # 56. Its intermediate y would depart at 54, so the prefix must cost 60.
        log = self.check_phase(7, self.second_pair, 6, {3, 6, 8}, 'exit', 329, [3, 6, 8])
        self.assertEqual([a.edge for a in log[:6]], [0, 3, 0, 1, 5, 6])

    def test_deeper_common_ancestor(self):
        edges = self.second_pair[:7] + self.second_pair[9:]
        self.check_phase(7, edges, 6, {3, 6}, 'exit', 173, [3])

    def test_early_success(self):
        edges = [(3, 1, 70), (1, 0, 1), (1, 2, 11), (2, 0, 1)]
        self.check_phase(4, edges, 3, {1}, 'exit', 82, [1])

    def test_outer_equality(self):
        for i in (0,1):
            edges = [(0, 1, 70 + Fraction(i, 2**80)), (1, 2, 1), (2, 3, 10)]
            g = Graph(4, edges)
            labels = shortest(g, 0, set(), deadlines={2: 50*g.scale}, default=70*g.scale)
            self.assertEqual(2 in labels.dist, i == 0)
            self.assertNotIn(3, labels.dist)

    def test_frozen_ball(self):
        # Remove a failed shortcut. A vertex remains in the frozen tree even
        # when its new optimistic distance exceeds the original radius.
        g = Graph(7, self.second_pair)
        known = {3}
        labels = shortest(g, 6, known)
        self.assertEqual(labels.dist[1], 56)
        labels = shortest(g, 6, known, deadlines={3: 50, 4: 50}, default=70)
        self.assertEqual(labels.dist[1], 60)
        self.assertEqual(labels.dist[2], 60)

    def test_cap_too_small(self):
        g = Graph(3, [(0, 1, 5), (1, 2, 1), (0, 2, 100)])
        w = World(g, 0, 2, {1})
        tr = Traveller(g, 0, 2, w.attempt)
        self.assertFalse(tr.phase(Fraction(59, 10), 'left'))
        self.assertFalse(w.log)
        self.assertFalse(tr.phase(Fraction(6), 'right'))
        self.assertEqual((w.length, w.position, tr.known), (10, 0, {1}))
        self.assertTrue(tr.phase(Fraction(100), 'exit'))
        self.assertEqual(w.length, 110)

    def test_rational_and_parallel(self):
        g = Graph(3, [(0, 1, Fraction(1, 3)), (0, 1, Fraction(3, 4)), (1, 2, 2)])
        self.assertEqual(g.scale, 12)
        w = simulate(g, 0, 2, {0}, 2026)
        self.assertEqual(Fraction(w.length, g.scale), Fraction(11, 4))

    def test_overshoot_cutoff(self):
        # Long edge crosses both thresholds. No cost for a blocked edge.
        for order in ('exit', 'left', 'right'):
            self.check_phase(2, [(1, 0, 79), (1, 0, 80)], 1, {0}, order, 80, [0])

    def test_visit_target_once(self):
        g = Graph(3, [(0, 1, 3), (1, 2, 1)])
        w = simulate(g, 1, 1, {0}, 4)
        self.assertEqual((w.length, w.log), (0, []))
        w = simulate(g, 0, 1, set(), 3)
        self.assertEqual([a.edge for a in w.log], [0])
        self.assertEqual(simulate(Graph(1, []), 0, 0, set(), 0).length, 0)

    def test_unreachable(self):
        g = Graph(3, [(0, 1, 3), (1, 2, 1)])
        with self.assertRaisesRegex(ValueError, 'route'):
            simulate(g, 0, 2, {1}, 77)

    def test_large_ratio(self):
        g = Graph(3, [(0, 1, 1), (1, 2, 2), (0, 2, 2**500)])
        w = simulate(g, 0, 2, {1}, 77)
        self.assertEqual(w.length, 2**500 + 2)

    def test_missing_labels_no_float_coercion(self):
        a = 2**1200
        graph = Graph(3, [(0,1,8*a), (1,2,a)])
        self.assertEqual(simulate(graph, 0, 1, set(), 1).length, 8*a)
        g = Graph(3, [(0,1,7*a), (1,2,a), (0,2,8*a)])
        w = World(g, 0, 2, {1})
        ok = Traveller(g, 0, 2, w.attempt).phase(8*a, 'right')
        self.assertTrue(ok)
        self.assertEqual(w.length, 22*a)

    def test_logging_format(self):
        g = Graph(2, [(0,1,10)])
        for tape in ([(0, 'blocked')], [(0, True), None], [None], [(0, True, 7)],
                     [(False, True)], [(0, True), (0, True)]):
            with self.assertRaises(ValueError):
                replay(g, 0, 1, tape, 1)
        with self.assertRaises(ValueError):
            World(g, 0, 1, [0, False])
        with self.assertRaises(ValueError):
            audit(g, 0, 1, [0, False], [(0,True)])

    def test_invalid_input(self):
        for bad in (0, -1, 1.5, True):
            with self.assertRaises((TypeError, ValueError)):
                Graph(2, [(0, 1, bad)])
        with self.assertRaises(ValueError):
            Graph(2, [(0, -1, 2)])
        g = Graph(3, [(0, 1, 5), (1, 2, 5)])
        with self.assertRaises(ValueError):
            simulate(g, -1, 2, set(), 0)
        with self.assertRaises(ValueError):
            simulate(g, 0, 2, {-1}, 0)
        with self.assertRaises(ValueError):
            World(g, 0, 2, set()).attempt(1)

    def test_replay_and_only_local_observation(self):
        g = Graph(7, self.second_pair)
        for seed in range(48):
            failures = {3, 6, 8}
            w = simulate(g, 6, 0, failures, seed)
            self.assertEqual(audit(g, 6, 0, failures, w.log), w.length)
            replay(g, 6, 0, w.log, seed)
            untouched = set(range(len(g.edges))) - {a.edge for a in w.log}
            w2 = simulate(g, 6, 0, failures ^ untouched, seed)
            self.assertEqual(w2.log, w.log)
            with self.assertRaises(ValueError):
                replay(g, 6, 0, w.log[:-1], seed)


class TestSchedule(unittest.TestCase):
    def test_rounding(self):
        for bits in (1, 2, 5, 7):
            m = 1 << bits
            q = m*m
            for j in range(m):
                u = shift(j, bits)
                ideal_power = Fraction(8, 7)**j
                self.assertLessEqual(ideal_power, u**m)
                self.assertLessEqual(u**m, ideal_power*Fraction(q+1, q)**(2*m))

    def test_monotonic_coverage(self):
        # First cap at or above an integer distance, with exact equalities.
        r = Fraction(8, 7)
        for first in (Fraction(3), Fraction(13, 3)):
            for d in (first, first+1, first*r**17, Fraction(10**20)):
                a = grid(first, d)
                self.assertGreaterEqual(a, d)
                self.assertLess(a/r, d)
        self.assertEqual(grid(Fraction(8), 7), 8)

    def test_order_coin(self):
        class Tape:
            def __init__(self, vals):
                self.vals = iter(vals)
            def getrandbits(self, _):
                return next(self.vals)
        for bits in (2, 3, 8):
            m = 1 << bits
            decisions = [mode(Tape([j, t]), bits) for j in range(m) for t in (0, 1)]
            self.assertEqual(decisions.count('left'), decisions.count('right'))
            self.assertEqual(decisions.count('left'), round(Fraction(2*m, 3)))


if __name__ == '__main__':
    unittest.main()
