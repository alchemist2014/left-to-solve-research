"""Physical walks and exact finite tickets for count-free cyclic search."""

from collections.abc import Sequence
from fractions import Fraction as F
from math import factorial
import unittest

from ctp.cyclic import navigate
from ctp.graph import Graph
from ctp.sim import World, audit, replay, simulate
from tests.test_size import Draw, Tape, parallel


def polynomial(x: F, degree: int) -> F:
    """Sum the defining series independently of the policy's recurrence."""
    return sum((x**i / factorial(i) for i in range(degree + 1)), F(0))


def note(
    phase: str,
    edge: int | None,
    failure: int | None,
    size: int,
    *,
    known: bool = False,
    accepted: bool = False,
    cutoff: int | None = None,
) -> dict:
    return dict(
        phase=phase,
        edge=edge,
        failure=failure,
        size=size,
        known=known,
        accepted=accepted,
        cutoff=cutoff,
    )


class CyclicWalk(unittest.TestCase):
    def walk(
        self,
        graph: Graph,
        closed: set[int],
        draws: Sequence[Draw],
        edges: Sequence[int],
    ) -> World:
        world = World(graph, 0, 1, closed)
        tape = Tape(draws)
        result = navigate(graph, 0, 1, world.attempt, bitsource=tape, notes=world.notes)
        self.assertIsNone(result)
        self.assertFalse(tape.remaining)
        self.assertEqual([a.edge for a in world.log], list(edges), world.notes)
        self.assertEqual(audit(graph, 0, 1, closed, world.log), world.length)
        return world

    def test_no_budget_or_randomness_for_identical_endpoints(self) -> None:
        graph = Graph(1, [])
        records = []
        navigate(graph, 0, 0, self.fail, bitsource=Tape([]), notes=records)
        self.assertEqual(records, [])
        with self.assertRaises(TypeError):
            navigate(graph, 0, 0, self.fail, k=0)

    def test_invalid_public_inputs_fail_before_attempts_or_draws(self) -> None:
        for s, t in ((-1, 1), (False, 1), (0, None), (0, 2), (2, 2)):
            with self.subTest(s=s, t=t), self.assertRaises(ValueError):
                navigate(parallel(1), s, t, self.fail, bitsource=Tape([]))
        for graph in (
            Graph(2, []),
            Graph(3, [(0, 1, 1)]),
            Graph(3, [(0, 1, 1), (1, 2, 1), (2, 1, 1)]),
            Graph(2, [(0, 1, 1), (1, 1, 1)]),
        ):
            with self.subTest(edges=graph.edges), self.assertRaises(ValueError):
                navigate(graph, 0, 1, self.fail, bitsource=Tape([]))

    def test_one_route_always_draws_once_even_at_extreme_depth(self) -> None:
        depth = 10001
        graph = Graph(depth + 1, [(0, depth, 1)] + [(i, i - 1, 1) for i in range(depth, 1, -1)])
        world = self.walk(graph, set(), [(10, -1)], range(depth))
        self.assertEqual(world.notes, [note("cheap", 0, None, 1)])
        self.assertEqual(world.length, depth)

    def test_pruned_branches_source_loops_and_ties_by_child_id(self) -> None:
        # The branch at edge 0 wins its tie with direct edge 1 despite leaf 2's larger ID.
        graph = Graph(
            5,
            [
                (1, 2, 1),
                (0, 1, 2),
                (2, 0, 1),
                (0, 2, 1),
                (0, 0, 1),
                (2, 3, 1),
                (3, 4, 1),
            ],
        )
        world = self.walk(graph, {0, 4, 5}, [(14, 0)], [2, 0, 2, 1])
        self.assertEqual(world.notes, [note("cheap", 2, 0, 3), note("cheap", 1, None, 3)])
        self.assertEqual(world.length, 4)

    def test_nonzero_shift_has_an_exact_half_open_boundary(self) -> None:
        boundary = polynomial(F(1, 2), 15)
        for delta, size in ((F(1, 2**200), 2), (F(0), 1)):
            graph = parallel(1, boundary - delta)
            world = self.walk(graph, {0}, [(12, 2048)], [0, 1])
            self.assertEqual([n["size"] for n in world.notes], [size, size])

    def test_cutoff_rounds_down_and_strict_comparison_changes_the_walk(self) -> None:
        # A rejected probe keeps its exclusion. At acceptance the sweep starts past 11.
        graph = parallel(*([1] * 10), F(5, 4), F(3, 2), 2)
        cutoff = (2**21 * F(3, 2)) // polynomial(F(1), 21)
        for accepted, ticket, target in ((True, cutoff - 1, 12), (False, cutoff, 10)):
            with self.subTest(ticket=ticket):
                draws = [(18, 0), (12, 11), (21, ticket)]
                world = self.walk(graph, {*range(10), 11}, draws, [*range(10), 11, target])
                self.assertEqual(
                    world.notes,
                    [note("cheap", i, i, 13) for i in range(10)]
                    + [
                        note("draw", 11, 11, 13, accepted=accepted, cutoff=cutoff),
                        note("sweep" if accepted else "cheap", target, None, 13),
                    ],
                )

    def test_known_pivot_reuses_rejected_failure_and_wraps_without_an_extra_coin(self) -> None:
        graph = parallel(*([1] * 23))
        cutoff = 2**23 // polynomial(F(1), 23)
        draws = [(20, 0), (13, 22), (23, cutoff), (13, 45), (23, 0)]
        edges = [*range(10), 22, *range(10, 22)]
        world = self.walk(graph, {*range(21), 22}, draws, edges)
        self.assertEqual(world.notes[10], note("draw", 22, 22, 23, cutoff=cutoff))
        self.assertEqual(
            world.notes[21:],
            [
                note("draw", 22, 22, 23, known=True, accepted=True, cutoff=cutoff),
                note("sweep", 20, 20, 23),
                note("sweep", 21, None, 23),
            ],
        )

    def test_seeded_replay_needs_only_recorded_reports_and_rejects_tampering(self) -> None:
        graph = parallel(*([1] * 23))
        closed = set(range(22))
        for seed in range(16):
            world = simulate(graph, 0, 1, closed, seed, strategy=navigate)
            self.assertEqual(audit(graph, 0, 1, closed, world.log), world.length)
            replay(graph, 0, 1, world.log, seed, strategy=navigate)
            with self.assertRaises(ValueError):
                replay(graph, 0, 1, world.log[:-1], seed, strategy=navigate)

    def test_shifted_cutoff_distinguishes_exact_grid_price_from_just_below(self) -> None:
        # At half shift the first bucket's upper endpoint is P(1/2), even in scaled units.
        price = F(3, 4) * polynomial(F(1, 2), 21)
        exact = 3 * 2**19
        draws = [(18, 2**17), (12, 11), (21, exact - 1)]
        for delta, target, cutoff in ((F(0), 12, exact), (F(1, 2**200), 10, exact - 1)):
            graph = parallel(*([1] * 11), price - delta, F(3, 2))
            world = self.walk(graph, {*range(10), 11}, draws, [*range(10), 11, target])
            self.assertEqual(world.notes[10]["cutoff"], cutoff)
            self.assertEqual(world.notes[10]["accepted"], target == 12)

    def test_last_retained_ticket_hits_open_leaf_and_padding_starts_a_new_block(self) -> None:
        # The final DFS positions are 12, 11, 13. Their prices are 5/4, 2, 3/2.
        graph = Graph(
            3,
            [(0, 1, 1)] * 10 + [(2, 1, F(1, 4)), (0, 2, F(7, 4)), (0, 2, 1), (0, 1, F(3, 2))],
        )
        closed = set(range(11))
        # 4096 = 315*13 + 1. The last retained ticket jumps straight to 13.
        world = self.walk(graph, closed, [(18, 0), (12, 4094)], [*range(10), 13])
        self.assertEqual(world.notes[10:], [note("draw", 13, None, 13)])
        self.assertEqual(F(world.length, graph.scale), F(3, 2))

        world = self.walk(graph, closed, [(18, 0), (12, 4095)], [*range(10), 12, 10, 12, 13])
        self.assertEqual(
            world.notes[10:],
            [note("draw", None, None, 13), note("cheap", 12, 10, 13), note("cheap", 13, None, 13)],
        )
        self.assertEqual(F(world.length, graph.scale), F(7, 2))

    def test_known_tied_noncanonical_leaf_never_draws_for_acceptance(self) -> None:
        graph = Graph(
            3,
            [(0, 1, 1)] * 9 + [(2, 1, F(1, 4)), (0, 2, F(3, 4)), (0, 2, F(3, 4)), (0, 1, 1)],
        )
        world = self.walk(graph, set(range(10)), [(18, 0), (12, 10)], [*range(9), 10, 9, 10, 12])
        self.assertEqual(world.notes[10], note("draw", 11, 9, 12, known=True))
        self.assertEqual(world.notes[11], note("cheap", 12, None, 12))

    def test_live_noncanonical_probe_loses_the_whole_interval_then_its_minimum_can_win(
        self,
    ) -> None:
        graph = Graph(
            3,
            [(0, 1, 1)] * 20 + [(2, 1, F(1, 4)), (0, 2, F(7, 4)), (0, 2, F(3, 4)), (1, 0, F(3, 2))],
        )
        draws = [(20, 0), (13, 21), (13, 20), (23, 0)]
        edges = [*range(10), 21, 20, 21, *range(10, 20), 23]
        world = self.walk(graph, set(range(21)), draws, edges)
        cutoff = 2**23 // polynomial(F(1), 23)
        self.assertEqual(world.notes[10], note("draw", 21, 20, 23))
        self.assertEqual(
            world.notes[21:],
            [
                note("draw", 22, 20, 23, known=True, accepted=True, cutoff=cutoff),
                note("sweep", 23, None, 23),
            ],
        )
        self.assertEqual(F(world.length, graph.scale), 5)

    def test_an_earlier_failure_shrinks_the_next_snapshot_but_preserves_the_grid(self) -> None:
        # M=17. Only 11 of the 16 routes of price 4 remain for the second bucket.
        graph = Graph(
            3,
            [(1, 2, F(1, 4)), (0, 2, F(3, 4))] + [(0, 2, F(15, 4))] * 5 + [(0, 1, 4)] * 11,
        )
        draws = [(19, 0), (12, 11), (22, 0)]
        world = self.walk(graph, {0, *range(7, 17)}, draws, [1, 0, 1, *range(7, 18)])
        cutoff = (4 * 2**22) // polynomial(F(1), 22) ** 2
        self.assertEqual(world.notes[0], note("cheap", 1, 0, 1))
        self.assertEqual(
            world.notes[11:],
            [
                note("draw", 7, 7, 11, known=True, accepted=True, cutoff=cutoff),
                note("sweep", 17, None, 11),
            ],
        )

    def test_exhaustion_in_each_phase_advances_to_the_next_bucket(self) -> None:
        for m, draws, earlier, last_phase in (
            (10, [(17, 0)], [*range(10)], "cheap"),
            (11, [(18, 0), (12, 10), (21, -1)], [*range(11)], "draw"),
            (11, [(18, 0), (12, 10), (21, 0)], [*range(11)], "draw"),
            (13, [(18, 0), (12, 11), (21, 0)], [*range(10), 11, 12, 10], "sweep"),
        ):
            with self.subTest(draws=draws):
                graph = parallel(*([1] * m), 4)
                world = self.walk(graph, set(range(m)), draws, [*earlier, m])
                self.assertEqual(world.notes[-2]["phase"], last_phase)
                self.assertEqual(world.notes[-1], note("cheap", m, None, 1))

    def test_nested_losses_preserve_the_first_failure_and_the_static_minimum(self) -> None:
        # Outside the theorem's promise. Edge 1 fails first, then 0 via leaf 2.
        # The outer failure must neither reclaim 1 nor promote 2 to canonical.
        graph = Graph(
            3,
            [(1, 2, F(1, 4)), (0, 2, F(3, 4)), (0, 2, F(5, 4))]
            + [(0, 1, F(5, 4))] * 8
            + [(0, 1, 2)],
        )
        edges = [1, *range(3, 11), 2, 0, 2, 11]
        closed = {0, 1, *range(3, 11)}
        cutoff = 2**20 // polynomial(F(1), 20)
        first = self.walk(graph, closed, [(17, 0), (12, 0), (20, 0)], edges)
        self.assertEqual(
            first.notes[10], note("draw", 1, 1, 11, known=True, accepted=True, cutoff=cutoff)
        )
        second = self.walk(graph, closed, [(17, 0), (12, 1)], edges)
        self.assertEqual(second.notes[10], note("draw", 2, 0, 11, known=True))

    def test_exhausting_every_route_reports_no_survivor(self) -> None:
        graph = parallel(*([1] * 13))
        world = World(graph, 0, 1, range(13))
        tape = Tape([(18, 0), (12, 11), (21, 0)])
        with self.assertRaisesRegex(ValueError, "no surviving route"):
            navigate(graph, 0, 1, world.attempt, bitsource=tape)
        self.assertFalse(tape.remaining)
        self.assertEqual(world.log, [(i, False) for i in [*range(10), 11, 12, 10]])

    def test_default_randomness_and_nonstandard_endpoints(self) -> None:
        graph = Graph(3, [(2, 0, 5), (1, 0, 1), (2, 1, 1)])
        world = World(graph, 2, 0, set())
        navigate(graph, 2, 0, world.attempt)
        self.assertEqual(world.log, [(2, True), (1, True)])

    def test_sweep_retraces_the_prefix_and_skips_newly_excluded_descendants(self) -> None:
        # The remaining DFS order is 13,12,14,15. Route 15 is cheaper than 14.
        graph = Graph(
            4,
            [(0, 1, 1)] * 10
            + [
                (1, 2, F(1, 8)),
                (2, 3, F(1, 8)),
                (3, 0, F(7, 4)),
                (0, 3, F(3, 4)),
                (0, 2, F(11, 8)),
                (1, 0, F(5, 4)),
            ],
        )
        for failed, suffix, winner in (
            (10, [13, 11, 10, 11, 13, 15], 15),
            (11, [13, 11, 13, 14, 10], 14),
        ):
            with self.subTest(failed=failed):
                draws = [(18, 0), (12, 0), (21, 0)]
                world = self.walk(graph, {*range(10), failed}, draws, [*range(10), *suffix])
                self.assertEqual(
                    world.notes[11:],
                    [note("sweep", 13, failed, 14), note("sweep", winner, None, 14)],
                )
                self.assertEqual(F(world.length, graph.scale), 3)

    def test_power_of_two_snapshot_has_no_padding_even_on_the_last_ticket(self) -> None:
        graph = parallel(*([1] * 16))
        world = self.walk(graph, set(range(10)), [(18, 0), (12, -1)], [*range(10), 15])
        self.assertEqual(world.notes[10:], [note("draw", 15, None, 16)])
