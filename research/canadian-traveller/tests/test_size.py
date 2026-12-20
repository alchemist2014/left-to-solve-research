"""Finite-bit decisions and physical walks for the route-count policies."""

from collections import deque
from collections.abc import Sequence
from fractions import Fraction as F
from itertools import combinations
from math import factorial
import unittest

from ctp.graph import Graph
from ctp.size import _Bucket
from ctp.sim import World, audit, replay, simulate
from ctp.size import blocks, ceil_power, floor_power, mark_credit, navigate, select


Draw = tuple[int, int]


class Tape:
    """Check both the number and width of draws. A ticket of -1 means the last."""

    def __init__(self, draws: Sequence[Draw]) -> None:
        self.remaining = deque(draws)

    def getrandbits(self, width: int) -> int:
        if not self.remaining:
            raise AssertionError(("unexpected draw", width))
        expected, ticket = self.remaining.popleft()
        if width != expected or not -1 <= ticket < 1 << width:
            raise AssertionError((width, expected, ticket))
        return ticket % (1 << width)


def parallel(*prices: int | F, padding: int = 0) -> Graph:
    """Unused target spokes raise the allowable k without changing route count."""
    edges = [(0, 1, price) for price in prices]
    return Graph(2 + padding, edges + [(1, 2 + i, 1) for i in range(padding)])


class ExactChoices(unittest.TestCase):
    def test_dyadic_root_endpoints_both_rounding_directions(self) -> None:
        for power in (F(1, 2**13), F(1), F(2**441)):
            for degree in (2, 3, 4, 5):
                value = power**degree
                tiny = value / 2**300
                for offset, lo, hi in (
                    (-tiny, power / 2, power),
                    (F(0), power, power),
                    (tiny, power, power * 2),
                ):
                    with self.subTest(power=power, degree=degree, offset=offset):
                        self.assertEqual(floor_power(value + offset, degree), lo)
                        self.assertEqual(ceil_power(value + offset, degree), hi)

    def test_auto_ties_favor_companion_then_wide(self) -> None:
        # x = K epsilon, D^2 = 1024, K^(3/5) D^(1/5) = 8192.
        tiny = F(1, 2**170)
        for x, wanted in (
            (F(0), "companion"),
            (F(1024), "companion"),
            (1024 + tiny, "narrow"),
            (8192 - tiny, "narrow"),
            (F(8192), "wide"),
            (F(10**400), "wide"),
        ):
            self.assertEqual(select(2**20, 32, x / 2**20), wanted)
        self.assertEqual(select(2**30, 2**10, F(1)), "companion")

    def test_marker_equality_and_running_minimum(self) -> None:
        b, g = F(1, 2**50), 2**129
        self.assertTrue(blocks(b, F(0), g))
        self.assertFalse(blocks(b, F(1, 2**200), g))
        self.assertTrue(blocks(b / 2, F(g), g))
        self.assertFalse(blocks(b / 2, F(g) + F(1, 2**200), g))
        self.assertFalse(blocks(F(1, 2**48), F(0), g))

    def test_variance_uses_the_actual_price_and_the_epoch_mean(self) -> None:
        bucket = _Bucket(8, 4, F(27, 10), 8, None, antichain=True, increment=None)
        bucket.fail(4, F(6, 5), F(3, 2), 0, -1)
        self.assertEqual(bucket.credits, {-1: (1, F(1, 4))})
        bucket.thresholds(F(6, 5))
        self.assertEqual(bucket.mean, F(6, 5))
        bucket.fail(3, F(5, 4), F(13, 10), 0, -1)
        bucket.fail(2, F(7, 6), F(7, 6), 2, 2)
        self.assertEqual(bucket.credits, {-1: (2, F(13, 50)), 2: (1, F(1, 900))})
        bucket.thresholds(F(7, 6))
        self.assertEqual(bucket.mean, F(29, 24))

    def test_only_markers_after_the_first_live_position_can_stop_a_scan(self) -> None:
        # Synthetic local records exercise a less common equality of labels.
        bucket = _Bucket(16, 2, F(27, 10), 5, Tape([(30, 1)]), antichain=False, increment=None)
        bucket.records = [(3, F(3, 2)), (2, F(3, 2))]
        bucket.markers[2] = [F(1), F(1, 2**50)]
        prices = [F(2), F(3, 2), F(21, 10), F(2), F(1)]
        self.assertEqual(bucket.window({0, 1, 4}, prices), ([0, 1], F(3, 2)))
        self.assertEqual(bucket.window({0, 4}, prices), ([0, 4], F(1)))
        self.assertEqual(bucket.window({2, 4}, prices), ([2, 4], F(1)))

    def test_moving_pilot_grid_past_cutoff_keeps_same_choice_and_credit(self) -> None:
        prices = tuple(F(p, 40) for p in (70, 66, 52, 43))
        for z, pos, expected in ((59, 2, (0, True)), (61, 2, (0, True)), (66, 1, (1, False))):
            x = next(i for i, p in enumerate(prices) if p <= F(z, 40))
            self.assertEqual(x, pos)
            self.assertEqual(mark_credit(x, 0, prices[x], F(60, 40), True), expected)
        self.assertEqual(mark_credit(2, 0, F(3, 2), F(3, 2), True), (0, True))
        self.assertEqual(mark_credit(2, 2, F(3, 2), F(3, 2), False), (2, False))


class SizeWalk(unittest.TestCase):
    def walk(
        self,
        graph: Graph,
        closed: set[int],
        k: int,
        draws: Sequence[Draw],
        edges: Sequence[int],
        mode: str = "wide",
        antichain: bool = False,
    ) -> World:
        world = World(graph, 0, 1, closed)
        tape = Tape(draws)
        navigate(
            graph,
            0,
            1,
            world.attempt,
            k=k,
            bitsource=tape,
            notes=world.notes,
            mode=mode,
            antichain=antichain,
        )
        self.assertFalse(tape.remaining)
        self.assertEqual([a.edge for a in world.log], list(edges), world.notes)
        self.assertEqual(audit(graph, 0, 1, closed, world.log), world.length)
        return world

    def test_actual_wide_pilot_uses_grid_and_credits_whole_root(self) -> None:
        # M=3, K=16, D=2, J=60, log2(P0)=23, Q=2. The root is unready.
        graph = parallel(2, F(3, 2), 1, padding=12)
        start = [(8, 0), (1, 0), (1, 0)]
        self.walk(graph, {1}, 15, start + [(30, 1)], [2])
        active = start + [(30, 0), (60, -1), (23, 2**22), (60, 0)]
        world = self.walk(graph, {1}, 15, active, [1, 2])
        (record,) = world.notes
        self.assertEqual((record["edge"], record["failure"], record["position"]), (1, 1, 1))
        self.assertEqual((record["price"], record["minimum"], record["q"]), (F(3, 2), F(3, 2), 1))
        self.assertEqual(record["cutoff"], sum(F(1, factorial(i)) for i in range(12)))
        self.assertEqual((record["marker"], record["credit"]), (0, (0, 2)))
        self.assertTrue(record["pilot"])
        self.walk(graph, {1}, 15, start, [2], antichain=True)

    def test_light_edge_owner_differs_from_credit_and_markers_can_coincide(self) -> None:
        graph = parallel(1, F(3, 2), 2, padding=12)
        draws = [(8, 0), (1, 0), (1, 0), (30, -1), (60, 0), (60, -1)]
        first, second = self.walk(graph, {0, 1}, 15, draws, [0, 1, 2]).notes
        self.assertEqual(first["owner"], (0, 0))
        self.assertEqual(first["credit"], (0, 2))
        # R>1 by less than 2^-120. One credit still leaves the root unready.
        self.assertEqual(second["credit"], (0, 2))
        self.assertEqual(second["owner"], (0, 2))
        self.assertEqual((first["marker"], second["marker"]), (0, 0))

    def test_auto_selects_each_policy_with_capped_budget(self) -> None:
        loose = 10**70
        self.walk(parallel(1, 1, 1), {0}, loose, [(1, 0)], [0, 1], "auto")
        # K=64. ceil(8*epsilon*4096)=2979. Only the first 2979 tickets take DFS.
        narrow = parallel(F(12, 11), 1, padding=61)
        self.walk(narrow, set(), loose, [(12, 2978), (1, 0)], [0], "auto")
        bucket = [(12, 0), (1, 0)]
        self.walk(narrow, set(), loose, [(12, 2979)] + bucket, [1], "auto")
        self.walk(narrow, set(), loose, bucket, [1], "auto", True)
        wide = parallel(F(3, 2), 1, padding=61)
        self.walk(wide, set(), loose, bucket + [(30, -1)], [1], "auto")
        self.walk(wide, set(), loose, bucket, [1], "auto", True)

    def test_quadratic_band_equality_changes_the_actual_walk(self) -> None:
        for q, walk, credit, delta in (
            (F(3, 2), [0, 2, 3], (0, 7), F(1, 4)),
            (F(3, 2) - F(1, 2**180), [0, 1, 2, 3], (1, 1), F(1, 8)),
        ):
            graph = parallel(1, F(8, 5), q, q, *([F(9, 4)] * 4))
            path = self.walk(graph, {0, 1, 2}, 7, [(6, 0)] + [(1, 0)] * 7, walk, antichain=True)
            self.assertEqual(path.notes[1]["credit"], credit)
            self.assertEqual(path.notes[1]["cutoff"], q + delta)

    def test_narrow_uses_uncapped_depth_and_strict_dfs_boundary(self) -> None:
        # K=2 and eight leaves give D=4. At equality Q=1, so readiness is waived.
        order = [(1, 0)] * 7
        graph = parallel(F(9, 8), *([1] * 7))
        self.walk(graph, set(), 1, [(2, 0)] + order, [0], "narrow", True)
        self.walk(graph, set(), 1, [(2, -1)] + order, [0], "narrow")
        below = parallel(F(9, 8) - F(1, 2**160), *([1] * 7))
        self.walk(below, set(), 1, order, [0], "narrow")

    def test_narrow_cutoff_in_original_units_on_shifted_grid(self) -> None:
        # K=4, D=3, Q=2. The shared shift has a<1, yet delta is exactly 1/8.
        for extra, first in ((F(0), 0), (F(1, 2**180), 1)):
            graph = parallel(F(9, 8) + extra, 1, F(5, 4), 1)
            self.walk(graph, set(), 3, [(4, 8)] + [(1, 0)] * 3, [first], "narrow", True)

    def test_nested_failure_records_live_minimum_beyond_marker(self) -> None:
        graph = Graph(
            3,
            [
                (0, 2, F(17, 20)),
                (0, 2, F(3, 4)),
                (0, 2, F(31, 40)),
                (2, 1, F(1, 4)),
                (0, 1, F(11, 10)),
            ],
        )
        draws = [(5, -1), (5, 0)] + [(1, 0)] * 3
        world = self.walk(graph, {1, 3}, 4, draws, [1, 0, 3, 0, 4], "narrow")
        first, second = world.notes
        self.assertEqual((first["marker"], first["credit"]), (1, None))
        # Position 2 lies behind that marker but its route owns the new minimum.
        self.assertEqual(
            (second["failure"], second["q"], second["minimum"]), (3, F(11, 10), F(41, 40))
        )
        self.assertEqual(F(world.length, graph.scale), F(14, 5))

    def test_exact_bucket_boundary_and_fresh_order(self) -> None:
        # K=2, U=4. P(1/4) is the first point of the second occupied bucket.
        z = sum((F(1, 4**i * factorial(i)) for i in range(6)), F(0))
        start = [(2, 1), (1, 0), (30, -1)]
        self.walk(parallel(z - F(1, 2**160), 1), set(), 1, start, [0])
        draws = start + [(24, -1), (1, 1), (30, -1)]
        self.walk(parallel(z, 1), {1}, 1, draws, [1, 0])

    def test_pruned_ternary_vertex_uses_two_independent_reversals(self) -> None:
        graph = Graph(4, [(0, 0, 1), (0, 1, 1), (1, 0, 1), (0, 1, 1), (1, 2, 1), (2, 3, 1)])
        for root, inner, edges in ((0, 0, [1, 2]), (0, 1, [1, 3]), (1, 0, [2]), (1, 1, [3])):
            self.walk(graph, {1}, 1, [(1, root), (1, inner)], edges, "narrow")

    def test_no_randomness_for_buckets_eliminated_by_earlier_failure(self) -> None:
        graph = Graph(3, [(0, 2, 1), (2, 1, 1), (0, 2, 2**1100), (1, 0, 2**1104)])
        draws = [(2, 0), (1, 0), (1, 0), (30, -1), (24, 0), (1, 1), (1, 1), (30, -1)]
        world = self.walk(graph, {1}, 1, draws, [0, 1, 0, 3])
        self.assertEqual(world.length, 2**1104 + 2)

    def test_deep_single_route_and_chainless_special_cases(self) -> None:
        count = 1300
        graph = Graph(count + 1, [(0, count, 1)] + [(i, i - 1, 1) for i in range(count, 1, -1)])
        self.walk(graph, set(), 1, [(2, 0)], range(count), antichain=True)
        for mode in ("auto", "wide", "narrow"):
            self.walk(parallel(3, 1), set(), 0, [], [1], mode)
            navigate(Graph(1, []), 0, 0, self.fail, k=1, mode=mode, bitsource=Tape([]))

    def test_seeded_replay_uses_only_past_reports(self) -> None:
        graph = Graph(
            4, [(0, 0, 1), (3, 0, 1), (0, 2, 2), (3, 2, 1), (2, 1, 1), (0, 3, 6), (1, 0, 12)]
        )
        routes = ({1, 3, 4}, {2, 4}, {5, 3, 4}, {6})
        for closed in combinations(range(7), 2):
            if not any(path.isdisjoint(closed) for path in routes):
                continue
            promise = all(len(path.intersection(closed)) <= 1 for path in routes)
            for mode in ("wide", "narrow"):
                for antichain in (False, True) if promise else (False,):
                    with self.subTest(closed=closed, mode=mode, antichain=antichain):
                        world = simulate(
                            graph,
                            0,
                            1,
                            closed,
                            17,
                            strategy=navigate,
                            k=2,
                            mode=mode,
                            antichain=antichain,
                        )
                        self.assertEqual(audit(graph, 0, 1, closed, world.log), world.length)
                        self.assertNotIn(0, [a.edge for a in world.log])
                        replay(
                            graph,
                            0,
                            1,
                            world.log,
                            17,
                            strategy=navigate,
                            k=2,
                            mode=mode,
                            antichain=antichain,
                        )

    def test_rejects_invalid_public_inputs_before_any_draw_or_attempt(self) -> None:
        for k in (-1, False, None, 1.5):
            with self.subTest(k=k), self.assertRaises(ValueError):
                navigate(parallel(1), 0, 1, self.fail, k=k, bitsource=Tape([]))
        for promise in (1, "yes", None):
            with self.subTest(promise=promise), self.assertRaises(ValueError):
                navigate(parallel(1), 0, 1, self.fail, k=1, antichain=promise, bitsource=Tape([]))
        with self.assertRaises(ValueError):
            navigate(parallel(1), 0, 1, self.fail, k=1, mode="unknown", bitsource=Tape([]))
        for graph in (
            Graph(3, [(0, 1, 1), (1, 2, 1), (2, 1, 1)]),
            Graph(3, [(0, 1, 1)]),
            Graph(2, []),
        ):
            with self.assertRaises(ValueError):
                navigate(graph, 0, 1, self.fail, k=1, mode="wide", bitsource=Tape([]))
        for s, t in ((-1, 1), (0, 2)):
            with self.assertRaises(ValueError):
                navigate(parallel(1), s, t, self.fail, k=1, bitsource=Tape([]))

    def test_exhausted_routes_and_understated_k_stop_without_retry(self) -> None:
        for k in (1, 2):
            graph = parallel(1, 1)
            world = World(graph, 0, 1, {0, 1})
            with self.assertRaises(ValueError):
                navigate(
                    graph,
                    0,
                    1,
                    world.attempt,
                    k=k,
                    mode="wide",
                    antichain=True,
                    bitsource=Tape([(2 if k == 1 else 4, 0), (1, 0)]),
                )
            self.assertEqual(world.log, [(0, False), (1, False)])
