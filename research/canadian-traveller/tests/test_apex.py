"""Physical walks and finite coin boundaries for the source-deletion tree policy."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial
import unittest

from ctp.apex import navigate
from ctp.graph import Graph
from ctp.sim import World, audit, replay, simulate


def parallel(*prices):
    return Graph(2, [(0, 1, p) for p in prices])


class Tape:
    """A draw of -1 denotes the last point of the requested dyadic grid."""

    def __init__(self, draws):
        self.draws = list(draws)

    def getrandbits(self, width):
        if not self.draws:
            raise AssertionError(("unexpected draw", width))
        expected, value = self.draws.pop(0)
        if width != expected or not -1 <= value < 1 << width:
            raise AssertionError((width, expected, value))
        return value % (1 << width)


class Apex(unittest.TestCase):
    def walk(self, g, closed, k, draws, edges, mode="main"):
        world = World(g, 0, 1, closed)
        tape = Tape(draws)
        navigate(g, 0, 1, world.attempt, k=k, bitsource=tape, notes=world.notes, mode=mode)
        self.assertFalse(tape.draws)
        self.assertEqual([a.edge for a in world.log], edges, world.notes)
        self.assertEqual(audit(g, 0, 1, closed, world.log), world.length)
        return world

    def test_production_pilot_veto_after_two_failures(self):
        # K=3, Q=2, H=16. At the third trial F(Z-1)=2, I=0.
        # 4/(Z-1)^2 is between 1 and 2. Halving W doubles that threshold.
        graph = parallel(1, 1, F(5, 2), 1)
        for w, edge in ((-1, 3), (0, 2)):
            draws = [(4, 0), (1, 0), (56, 0), (20, w), (8, 240)] + [(100, -1)] * 2
            self.walk(graph, {0, 1}, 2, draws, [0, 1, edge], "auto")

    def test_record_is_subtree_minimum_before_exclusion(self):
        graph = Graph(4, [(0, 2, F(9, 4)), (0, 2, F(3, 4)), (0, 3, F(1, 2)),
                          (2, 1, F(1, 4)), (3, 2, F(1, 4)), (0, 1, F(13, 5)),
                          (0, 2, F(5, 4))])
        start = [(4, 0), (1, 0), (1, 0), (57, -1)]
        # The small marker hides route 2 from the window. Its price still
        # counts under closure 3, even though it would first encounter 4.
        world = self.walk(graph, {1, 3, 4}, 3, start + [(100, 0), (100, -1)],
                          [1, 0, 3, 0, 5])
        self.assertIn(("failure", 3, F(5, 2), 1), world.notes)
        self.assertEqual(F(world.length, graph.scale), F(71, 10))
        self.walk(graph, {1, 3, 4}, 3, start + [(100, -1)] * 3,
                  [1, 2, 4, 2, 0, 3, 0, 5])

    def test_marker_survives_parent_exclusion_and_retests_running_minimum(self):
        graph = Graph(3, [(0, 1, 1)] * 3 + [(0, 1, F(5, 2)), (0, 2, F(5, 4)),
                          (0, 2, F(1, 2)), (2, 1, F(1, 2)), (0, 1, 1)])
        start = [(6, 0), (1, 0), (1, 0), (59, -1)] + [(102, -1)] * 3
        # After three failures eta=1/2. Marker 5 stops trial 5 at q=7/4.
        # At trial 6 q=5/2. The smallest label still stops the window,
        # but U=b/4 now fails (12.1) because B_t has increased.
        for label, final in ((0, 3), ((1 << 16) - 1, 7)):
            world = self.walk(graph, {0, 1, 2, 5, 6}, 5, start + [(102, label), (102, -1)],
                              [0, 1, 2, 5, 4, 6, 4, final])
            self.assertIn(("failure", 6, F(7, 4), F(7, 4)), world.notes)

    def test_bucket_boundary_is_exact_and_shift_is_shared(self):
        # M=4, h=1, L=5. Just below z both leaves share the lower bucket.
        z = sum(F(1, 4**i * factorial(i)) for i in range(6))
        start = [(2, 1), (1, 0), (54, -1)]
        self.walk(parallel(z - F(1, 2**160), 1), set(), 1, start, [0])
        self.walk(parallel(z, 1), {1}, 1, start + [(98, -1), (1, 1), (54, -1)], [1, 0])

    def test_auto_mixture_and_original_price_tiers(self):
        # K=17, epsilon=1/12, two tiers. The first 342 of 512 indices choose DFS.
        mid = F(25, 24)
        graph = parallel(F(13, 12), mid, *([1] * 14))
        self.walk(graph, {2}, 16, [(9, 341), (1, 0)], [0], "auto")
        tier = [(9, 342), (9, 0), (1, 0)]
        # A permanent marker at 2 hides all later cheap leaves. The midpoint
        # and the maximum are in the same tier, so 0 beats 1 by position.
        self.walk(graph, {2}, 16, tier, [2, 0], "auto")
        lower = parallel(F(13, 12), mid - F(1, 2**160), *([1] * 14))
        self.walk(lower, set(), 16, tier, [1], "auto")

    def test_dfs_chamber_at_equality_and_independent_reversals(self):
        # k far above m still gives K=5 and K epsilon=1.
        graph = Graph(3, [(2, 0, 5), (0, 2, 4), (1, 2, 1), (0, 1, 5)])
        for root, inner, path in ((0, 0, [0, 2]), (0, 1, [1, 2]), (1, 0, [3])):
            self.walk(graph, set(), 10**80, [(1, root), (1, inner)], path, "auto")

    def test_permanent_exclusions_across_extreme_price_spreads(self):
        huge = 2**1100
        graph = Graph(3, [(0, 2, 1), (2, 1, 1), (0, 2, huge), (1, 0, 4 * huge)])
        world = simulate(graph, 0, 1, {1}, 19, strategy=navigate, k=1)
        self.assertEqual([a.edge for a in world.log], [0, 1, 0, 3])
        self.assertEqual(audit(graph, 0, 1, {1}, world.log), 4 * huge + 2)
        replay(graph, 0, 1, world.log, 19, strategy=navigate, k=1)

    def test_hidden_worlds_replay_without_knowledge_of_unseen_closures(self):
        graph = Graph(4, [(0, 0, 1), (3, 0, 1), (0, 2, 2), (3, 2, 1),
                          (2, 1, 1), (0, 3, 6), (1, 0, 12)])
        routes = ({1, 3, 4}, {2, 4}, {5, 3, 4}, {6})
        for size in range(4):
            for blocked in combinations(range(7), size):
                if not any(route.isdisjoint(blocked) for route in routes):
                    continue
                for mode in ("main", "dfs"):
                    opts = dict(strategy=navigate, k=3, mode=mode)
                    world = simulate(graph, 0, 1, blocked, 11, **opts)
                    self.assertEqual(audit(graph, 0, 1, blocked, world.log), world.length)
                    self.assertNotIn(0, [a.edge for a in world.log])
                    replay(graph, 0, 1, world.log, 11, **opts)

    def test_zero_budget_and_already_arrived_use_no_randomness(self):
        self.walk(parallel(3, 1), set(), 0, [], [1], "auto")
        navigate(Graph(1, []), 0, 0, self.fail, k=1, bitsource=Tape([]))

    def test_rejects_invalid_inputs_before_first_attempt(self):
        for k in (-1, False, None, 1.5):
            with self.assertRaises(ValueError):
                navigate(parallel(1), 0, 1, self.fail, k=k)
        cyclic = Graph(3, [(0, 1, 1), (1, 2, 1), (2, 1, 1)])
        for graph, mode in ((cyclic, "auto"), (parallel(1), "unknown")):
            with self.assertRaises(ValueError):
                navigate(graph, 0, 1, self.fail, k=1, mode=mode)

    def test_exhausted_or_understated_budget_stops_without_retry(self):
        for graph, k in ((parallel(1, 1), 2), (parallel(1, 1, 1), 1)):
            world = World(graph, 0, 1, {0, 1})
            with self.assertRaises(ValueError):
                navigate(graph, 0, 1, world.attempt, k=k, bitsource=Tape([(1, 0)]))
            self.assertEqual(world.log, [(0, False), (1, False)])
