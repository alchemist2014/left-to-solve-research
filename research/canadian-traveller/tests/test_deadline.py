"""Per-world travel bounds, exact query prices and one-failure execution."""
from fractions import Fraction as F
import unittest

from ctp.deadline import build, optimize_ratio, travel
from ctp.directed_world import Trip
from ctp.graph import Graph
from ctp.mandatory import Network


def mixed():
    # The only short path uses IDs 1,2,0,4 in that order. Deleting 4 is
    # outside the promise. The wrong-way parallel arc 5 cannot replace 2.
    g = Graph(6, [(3, 2, 1), (0, 1, 1), (2, 1, 1), (0, 3, 10), (3, 4, 1),
                  (2, 1, 1), (1, 1, 1), (0, 4, 1), (1, 5, 1)])
    return Network(g, [(1, 1), (1, 0), (0, 1), (1, 0), (1, 0),
                       (1, 0), (1, 1), (0, 0), (1, 0)])


class Deadline(unittest.TestCase):
    def assert_worlds(self, plan, clear, after_deletion, prices=None):
        net, s, t = plan.net, plan.s, plan.t
        self.assertEqual(len(after_deletion), len(net.graph.edges))
        if prices is None:
            prices = [1] * len(after_deletion)
        self.assertIs(type(plan.cost), int)
        self.assertIs(type(plan.length), int)
        self.assertEqual(plan.cost, sum(prices[e] for e in plan.queries))
        for e, optimum in [(None, clear), *enumerate(after_deletion)]:
            if optimum is None:
                continue
            with self.subTest(failure=e):
                trip = Trip(net, s, () if e is None else (e,))
                length = travel(net, s, t, trip.local, trip.step, trip.check, plan=plan)
                self.assertIs(type(length), int)
                self.assertEqual((trip.pos, trip.cost), (t, length))
                self.assertLessEqual(length, plan.ratio * optimum + plan.extra)
                queries = list(plan.queries)
                if e in queries:
                    queries = queries[:queries.index(e) + 1]
                    self.assertEqual(length, optimum)
                self.assertEqual(trip.checks, [(s, q) for q in queries[:len(trip.checks)]])
                if e is None or e in plan.queries:
                    self.assertEqual(len(trip.checks), len(queries))
                if e is None:
                    self.assertEqual(tuple(trip.steps), plan.path)
                    self.assertEqual(length, plan.length)

    def test_departure_deadline_equality_and_exact_internal_units(self):
        # At vertex 1, a failed exit costs 3 + 3 + 11 = 17. Its informed
        # optimum is 11, distinct from the clear optimum of 4.
        net = Network(Graph(3, [(0, 1, F(3, 7)), (1, 2, F(1, 7)),
                                (0, 2, F(11, 7))]), [(1, 1)] * 3)
        for ratio, extra, queries in ((F(17, 11), 0, ()),
                                      (F(17, 11) - F(1, 2**100), 0, (1,)),
                                      (1, 6, ()), (1, 5, (1,))):
            with self.subTest(ratio=ratio, extra=extra):
                p = build(net, 0, 2, ratio=ratio, extra=extra)
                self.assertEqual((p.ratio, p.extra), (ratio, extra))
                self.assertEqual((p.path, p.queries, p.length), ((0, 1), queries, 4))
                self.assert_worlds(p, 4, [11, 11, 4])
        for extra, ratio in [(0, F(17, 11)), (2, F(15, 11)), (6, 1)]:
            p = optimize_ratio(net, 0, 2, 0, extra=extra)
            self.assertEqual((p.ratio, p.extra, p.cost), (ratio, extra, 0))
            self.assert_worlds(p, 4, [11, 11, 4])
        trip = Trip(net, 0, {1})
        self.assertEqual(travel(net, 0, 2, trip.local, trip.step, trip.check), 17)
        self.assertEqual((trip.steps, trip.checks), ([0, 0, 2], []))

    def test_both_arrival_labels_matter_and_price_ties_choose_shortest(self):
        # Arrival at 2 costs either 2 queries' worth by time 2 or zero by
        # time 5. Only the early arrival can use the length-4 backup by 6.
        g = Graph(5, [(0, 1, 1), (1, 2, 1), (0, 2, 5), (2, 3, 1),
                      (2, 3, 4), (0, 4, 1), (4, 3, 2)])
        net = Network(g, [(1, 0)] * 7)
        for fee, path, queries, length in [(1, (2, 3), (3,), 6),
                                           (2, (0, 1, 3), (1,), 3),
                                           (100, (0, 1, 3), (1,), 3)]:
            prices = [1, 2, 1, fee, 1, 1, 8]
            with self.subTest(fee=fee):
                p = build(net, 0, 3, prices=prices)
                self.assertEqual((p.path, p.queries, p.length), (path, queries, length))
                self.assertEqual(p.cost, min(2, fee))
                self.assert_worlds(p, 3, [3] * 7, prices)

    def test_free_checks_still_run_and_rounded_zero_is_charged_in_full(self):
        net = mixed()
        for first, last, eps in [(0, 0, None), (0, 0, F(1, 4)),
                                 (2, 3, None), (1, 2**130, 1)]:
            prices = (last, 1, first, 1, 1, 1, 1, 1, 1)
            with self.subTest(prices=prices, epsilon=eps):
                p = build(net, 0, 4, prices=prices, epsilon=eps)
                self.assertIs(p.net, net)
                self.assertEqual((p.s, p.t, p.ratio, p.extra), (0, 4, 2, 0))
                self.assertEqual((p.path, p.queries), ((1, 2, 0, 4), (2, 0)))
                self.assertEqual((p.cost, p.length), (first + last, 4))
                self.assert_worlds(p, 4, [11, 11, 11, 4, None, 4, 4, 4, 4], prices)
                with self.assertRaises(AttributeError):
                    p.length = 1

    def test_rounding_can_trade_price_for_time(self):
        net = Network(Graph(4, [(0, 1, 1), (1, 3, 1), (0, 2, 1), (2, 3, 2)]),
                      [(1, 0)] * 4)
        prices = [1, 101, 1, 100]
        optimal = build(net, 0, 3, prices=prices)
        approx = build(net, 0, 3, prices=prices, epsilon=1)
        self.assertEqual((optimal.cost, optimal.length), (100, 3))
        self.assertEqual((approx.cost, approx.length), (101, 2))
        for plan in (optimal, approx):
            self.assert_worlds(plan, 2, [3, 3, 2, 2], prices)

    def test_clear_cap_is_exact_even_with_approximate_prices(self):
        d = 2**80
        net = Network(Graph(3, [(0, 1, d - 1), (1, 2, 1), (0, 2, d + 1)]),
                      [(1, 0)] * 3)
        for eps in (None, 1):
            p = build(net, 0, 2, ratio=1, epsilon=eps)
            self.assertEqual((p.queries, p.length), ((1,), d))
            self.assert_worlds(p, d, [d + 1, d + 1, d])
            p = build(net, 0, 2, ratio=F(d + 1, d), epsilon=eps)
            self.assertEqual((p.path, p.cost), ((2,), 0))
            self.assert_worlds(p, d, [d + 1, d + 1, d])
        p = optimize_ratio(net, 0, 2, 0)
        self.assertEqual((p.ratio, p.cost), (F(d + 1, d), 0))
        self.assert_worlds(p, d, [d + 1, d + 1, d])

    def test_additive_slack_allocated_across_three_triangles(self):
        # Bypass delays 2 and 3 save five units of price. Taking delay 4
        # first would leave too little slack to bypass another triangle.
        edges, prices, worlds = [], [], []
        for i, delay in enumerate((2, 3, 4)):
            edges.extend([(i, 4 + i, 5), (4 + i, i + 1, 5), (i, i + 1, 10 + delay)])
            prices.extend([1, delay, 1])
            worlds.extend([30 + delay, 30 + delay, 30])
        net = Network(Graph(7, edges), [(1, 1)] * 9)
        p = build(net, 0, 3, ratio=1, extra=5, prices=prices)
        self.assertEqual((p.path, p.queries, p.cost), ((2, 5, 6, 7), (7,), 4))
        self.assert_worlds(p, 30, worlds, prices)
        for eps in (F(1, 4), 1):
            a = build(net, 0, 3, ratio=1, extra=5, prices=prices, epsilon=eps)
            self.assertTrue(p.cost <= a.cost <= (1 + eps) * p.cost)
            self.assert_worlds(a, 30, worlds, prices)

    def test_stranding_cannot_be_fixed_by_any_finite_ratio(self):
        net = Network(Graph(4, [(0, 1, 1), (1, 3, 1), (0, 2, 1), (2, 3, 2)]),
                      [(1, 0)] * 4)
        self.assertIsNone(optimize_ratio(net, 0, 3, 0, extra=10**20))
        for limit in (1, 10**20):
            p = optimize_ratio(net, 0, 3, limit)
            self.assertEqual((p.ratio, p.cost, p.length), (1, 1, 2))
            self.assert_worlds(p, 2, [3, 3, 2, 2])

    def test_trivial_and_initially_disconnected(self):
        net = Network(Graph(3, [(0, 1, 1)]), [(1, 0)])
        for p in (build(net, 2, 2, epsilon=1), optimize_ratio(net, 2, 2, 0)):
            self.assertEqual((p.path, p.queries, p.cost, p.length), ((), (), 0, 0))
            self.assert_worlds(p, 0, [0])
        self.assertEqual(optimize_ratio(net, 2, 2, 0).ratio, 1)
        for s, t in ((1, 0), (0, 2), (-1, 0), (0, 3), (True, 1)):
            with self.subTest(s=s, t=t), self.assertRaises(ValueError):
                build(net, s, t)
            with self.subTest(s=s, t=t), self.assertRaises(ValueError):
                optimize_ratio(net, s, t, 1)

    def test_invalid_exact_parameters(self):
        net = Network(Graph(2, [(0, 1, 1)]), [(1, 0)])
        for key, invalid in [('ratio', [None, True, F(4, 5), 1.0]),
                             ('extra', [None, -1, True, F(1), 1.0]),
                             ('prices', [[], [1, 2], [-1], [True], [F(1)], '1']),
                             ('epsilon', [0, -1, True, 0.5, F(5, 4)])]:
            for value in invalid:
                with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                    build(net, 0, 1, **{key: value})
        for value in (-1, True, F(1), 1.0, None):
            with self.subTest(limit=value), self.assertRaises(ValueError):
                optimize_ratio(net, 0, 1, value)
            with self.subTest(extra=value), self.assertRaises(ValueError):
                optimize_ratio(net, 0, 1, 0, extra=value)

    def test_wrong_plan_rejected_before_callbacks(self):
        net = mixed()
        p = build(net, 0, 4)
        for other, s, t in [(mixed(), 0, 4), (net, 1, 4), (net, 0, 3)]:
            with self.assertRaises(ValueError):
                travel(other, s, t, self.fail, self.fail, self.fail, plan=p)


if __name__ == '__main__':
    unittest.main()
