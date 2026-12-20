"""Public DAGs, finite threshold laws and online search in paper/layers.tex."""
from fractions import Fraction as F
from itertools import accumulate
from random import Random
import unittest

from ctp.graph import Graph
from ctp.layered import LayeredTraveller, navigate, prepare, thresholds
from ctp.sim import World, audit, replay, simulate


class Words:
    """Fail on a missing draw, a wrong draw width or an unused random word."""

    def __init__(self, *draws):
        self.draws = iter(draws)

    def getrandbits(self, width):
        expected, value = next(self.draws, (None, None))
        if width != expected:
            raise AssertionError(f"requested {width} bits, expected {expected}")
        return value

    def exhausted(self):
        if next(self.draws, None) is not None:
            raise AssertionError("unused random word")


def forward(graph):
    return tuple((i, u) for i, (u, _, _) in enumerate(graph.edges))


def chain(lengths):
    return Graph(len(lengths) + 1, [(i, i + 1, w) for i, w in enumerate(lengths)])


class PublicDag(unittest.TestCase):
    def check_dag(self, graph, dag, arcs, heights):
        self.assertCountEqual(dag.arcs, arcs)
        self.assertCountEqual(dag.order, heights.keys())
        self.assertEqual(dict(dag.h), heights)
        self.assertIs(type(dag.L), int)
        self.assertTrue(all(type(h) is int for h in dag.h.values()))
        ranks = {v: i for i, v in enumerate(dag.order)}
        for e, u in arcs:
            v = graph.other(e, u)
            self.assertLess(ranks[u], ranks[v])
            self.assertGreaterEqual(dag.h[v] - dag.h[u], graph.edges[e][2])

    def test_all_shortest_parallel_reversed_loops_and_missing_labels(self):
        graph = Graph(7, [(1, 0, 2), (0, 1, 2), (3, 1, 3), (2, 0, 4), (2, 3, 1),
                          (3, 0, 9), (1, 1, 1), (2, 4, 1), (6, 5, 2)])
        dag = prepare(graph, 0, 3)
        self.check_dag(graph, dag, [(0, 0), (1, 0), (2, 1), (3, 0), (4, 2)],
                       {0: 0, 1: 2, 2: 4, 3: 5})
        self.assertEqual(dag.L, 5)
        back = prepare(graph, 3, 0, known=iter([2, 4]))
        self.check_dag(graph, back, [(5, 3)], {3: 0, 0: 9})
        self.assertEqual(back.L, 9)

    def test_explicit_pruning_from_both_ends_and_maximum_heights(self):
        graph = Graph(6, [(2, 0, 1), (0, 1, 4), (1, 2, 3), (2, 3, 2),
                          (2, 4, 99), (5, 3, 101), (0, 3, 1)])
        arcs = [(0, 0), (1, 0), (2, 1), (3, 2), (4, 2), (5, 5)]
        dag = prepare(graph, 0, 3, arcs=reversed(arcs))
        self.check_dag(graph, dag, arcs[:4], {0: 0, 1: 4, 2: 7, 3: 9})
        self.assertEqual(dag.L, 9)
        filtered = prepare(graph, 0, 3, arcs=arcs, known={2})
        self.check_dag(graph, filtered, [(0, 0), (3, 2)], {0: 0, 2: 1, 3: 3})
        self.assertEqual(filtered.L, 3)

    def test_no_floating_point_in_shortest_routes_or_levels(self):
        big = 10**400
        graph = Graph(3, [(1, 0, F(big, 3)), (1, 2, F(1, 7)),
                          (0, 2, F(big, 3) + F(2, 7))])
        dag = prepare(graph, 0, 2)
        self.check_dag(graph, dag, [(0, 0), (1, 1)], {0: 0, 1: 7*big, 2: 7*big + 3})
        self.assertEqual(dag.L, 7*big + 3)
        self.assertEqual(tuple(thresholds(dag).levels), (F(7*big, 7*big + 3),))

    def test_reject_bad_ids_nonincident_tails_duplicate_physical_ids_and_cycles(self):
        graph = Graph(4, [(0, 1, 1), (1, 2, 2), (2, 0, 3), (3, 3, 4)])
        for bad in (False, True, -1, 4, None, 1.0):
            with self.subTest(bad=bad):
                for s, t in ((bad, 2), (0, bad)):
                    with self.assertRaises(ValueError):
                        prepare(graph, s, t)
                with self.assertRaises(ValueError):
                    prepare(graph, 0, 2, known=[0, bad])
                for arc in ((bad, 0), (0, bad)):
                    with self.assertRaises(ValueError):
                        prepare(graph, 0, 2, arcs=[arc, (1, 1), (2, 0)])
        for arcs in ([], [(0, 0)], [(0, 2), (2, 0)], [(0, 0), (0, 0), (1, 1)],
                     [(0, 0), (0, 1), (2, 0)], [(0, 0), (1, 1), (2, 2)],
                     [(2, 0), (3, 3)]):
            with self.subTest(arcs=arcs), self.assertRaises(ValueError):
                prepare(graph, 0, 2, arcs=arcs)

    def test_disconnected_and_zero_trip_no_attempts_or_draws(self):
        graph = Graph(2, [])
        for exact in (False, True):
            navigate(graph, 1, 1, self.fail, bitsource=Words(), exact=exact)
        with self.assertRaises(ValueError):
            prepare(graph, 0, 1)
        with self.assertRaises(ValueError):
            navigate(graph, 0, 1, self.fail, bitsource=Words())


class FiniteLaw(unittest.TestCase):
    def check_profile(self, lengths):
        graph = chain(lengths)
        law = thresholds(prepare(graph, 0, graph.n - 1))
        levels = tuple(F(h, sum(lengths)) for h in accumulate(lengths[:-1]))
        self.assertEqual(tuple(law.levels), levels)
        self.assertEqual(law.bits, (16*len(levels) - 1).bit_length())
        size = 1 << law.bits
        self.assertEqual(len(law.masses), len(levels))
        self.assertEqual(len(law.counts), len(levels))
        self.assertEqual(sum(law.masses), 1)
        self.assertEqual(sum(law.counts), size)
        self.assertTrue(all(m >= 0 and type(m) in (int, F) for m in law.masses))
        self.assertTrue(all(n >= 0 and type(n) is int for n in law.counts))
        self.assertEqual(list(accumulate(law.counts)),
                         [int(size * w) for w in accumulate(law.masses)])
        exact_credit = rounded_credit = F(0)
        rounded = []
        start = 0
        for x, w, n in zip(levels, law.masses, law.counts):
            exact_credit += x * w / 2
            rounded_credit += x * n / (2*size)
            self.assertEqual(x - exact_credit, min(x, law.b))
            rounded.append(x - rounded_credit)
            self.assertLessEqual(rounded[-1], law.b + levels[-1] / (2*size))
            for word in range(start, start + n):
                rng = Words((law.bits, word))
                self.assertEqual(law.draw(rng), x)
                rng.exhausted()
            start += n
        self.assertEqual(law.rounded_cap, max(rounded))
        return law, tuple(rounded)

    def test_direct_parallel_links_have_no_paid_failures_or_draws(self):
        graph = Graph(2, [(0, 1, 3), (1, 0, 3)])
        law = thresholds(prepare(graph, 0, 1))
        self.assertEqual((law.b, law.rounded_cap, law.bits), (0, 0, 0))
        for entries in (law.levels, law.masses, law.counts):
            self.assertFalse(entries)
        for exact in (False, True):
            self.assertEqual(law.draw(Words(), exact=exact), 1)
            world = World(graph, 0, 1, {0})
            navigate(graph, 0, 1, world.attempt, bitsource=Words(), exact=exact)
            self.assertEqual(world.log, [(0, False), (1, True)])
            self.assertEqual(world.length, 3)

    def test_one_level_zero_masses_and_nondyadic_profiles(self):
        one, _ = self.check_profile([2, 3])
        self.assertEqual((one.b, tuple(one.counts)), (F(1, 5), (16,)))
        zero, _ = self.check_profile([1, 1, 2, 1])
        self.assertEqual(tuple(zero.masses), (0, 0, 1))
        self.assertEqual(tuple(zero.counts), (0, 0, 64))
        for profile in ([12, 1, 1, 2, 3], [1, 10, 3, 1, 2, 2, 1],
                        [1000, 999, 1, 1], [10**45, 1, 1, 1]):
            with self.subTest(profile=profile):
                self.check_profile(profile)

    def test_exact_cap_one_half_can_fail_after_rounding(self):
        for profile, weights, counts, charges in (
            ([15, 3, 2], (F(2, 3), F(1, 3)), (21, 11), (F(129, 256), F(639, 1280))),
            ([6, 3, 1], (F(1, 3), F(2, 3)), (10, 22), (F(81, 160), F(159, 320))),
        ):
            with self.subTest(profile=profile):
                law, rounded = self.check_profile(profile)
                self.assertEqual(law.b, F(1, 2))
                self.assertEqual(tuple(law.masses), weights)
                self.assertEqual(tuple(law.counts), counts)
                self.assertEqual(rounded, charges)
                self.assertGreater(2*law.rounded_cap, 1)

    def test_malformed_bit_provider_fails_early(self):
        graph = chain([15, 3, 2])
        plan = prepare(graph, 0, 3)
        law = thresholds(plan)
        for bad in (False, -1, 32, F(1), None):
            for exact, width in [(False, law.bits), (True, 2)]:
                with self.assertRaises(ValueError):
                    law.draw(Words((width, bad)), exact=exact)
            with self.assertRaises(ValueError):
                tr = LayeredTraveller(graph, 0, 3, self.fail, bitsource=Words((1, bad)))
                tr.phase(plan, F(9, 10))

    def test_exact_integer_sampling_retries_out_of_range_codes(self):
        law, _ = self.check_profile([15, 3, 2])
        for code, threshold in enumerate((F(3, 4), F(3, 4), F(9, 10))):
            rng = Words((2, 3), (2, 3), (2, code))
            self.assertEqual(law.draw(rng, exact=True), threshold)
            rng.exhausted()


class FixedThreshold(unittest.TestCase):
    def trace(self, graph, p, closed, bits, ids, *, success=True):
        s, t = 0, graph.n - 1
        world = World(graph, s, t, closed)
        rng = Words(*((1, value) for value in bits))
        tr = LayeredTraveller(graph, s, t, world.attempt, bitsource=rng, notes=world.notes)
        dag = prepare(graph, s, t, arcs=forward(graph))
        self.assertIs(tr.phase(dag, p), success)
        rng.exhausted()
        self.assertEqual(world.log, [(e, e not in closed) for e in ids])
        self.assertEqual(tr.known, set(ids) & set(closed))
        self.assertEqual(world.position, t if success else s)
        self.assertEqual(tr.pos, world.position)
        if success:
            self.assertEqual(audit(graph, s, t, closed, world.log), world.length)
        else:
            self.assertEqual(world.length,
                             sum(graph.edges[e][2] for e in ids if e not in closed))
        return world, tr, dag

    def test_outside_pruning_cannot_drop_the_parent_finish(self):
        # s,u,v,g,h,t. Only the outside child may discard g.
        graph = Graph(6, [(0, 1, 5), (0, 2, 6), (1, 3, 2), (3, 4, 1),
                          (4, 5, 2), (3, 5, 3), (2, 4, 2)])
        outside, _, _ = self.trace(graph, F(1, 2), {4}, [1, 0, 0],
                                   [1, 6, 4, 6, 1, 0, 2, 5])
        inside, _, _ = self.trace(graph, F(1, 2), {4}, [0], [0, 2, 3, 4, 3, 5])
        self.assertEqual((outside.length, inside.length), (26, 12))

    def test_skip_upstream_when_outside_removed_all_exits(self):
        # s,u,v,g,w,t. The outside v approach proves both exits from g closed.
        graph = Graph(6, [(0, 1, 50), (0, 2, 60), (1, 3, 20), (2, 3, 10),
                          (3, 5, 30), (3, 5, 30), (0, 4, 49), (4, 5, 51)])
        world, _, _ = self.trace(graph, F(49, 100), {4, 5}, [1, 1, 0],
                                 [1, 3, 4, 5, 3, 1, 6, 7])
        self.assertEqual(world.length, 240)

    def test_tie_at_threshold_terminal_portal_and_lexicographic_low_path(self):
        graph = Graph(3, [(0, 1, 1), (1, 2, 1), (0, 2, 2)])
        self.trace(graph, F(1, 2), {1}, [], [2])
        self.trace(graph, F(1, 2) + F(1, 10**80), {1}, [], [0, 1, 0, 2])
        self.trace(graph, 1, set(), [], [0, 1])

    def test_edge_disjoint_paths_sharing_vertex_rewind_only_to_portal(self):
        graph = Graph(4, [(0, 1, 2), (1, 2, 1), (1, 2, 1), (2, 3, 1), (2, 3, 1)])
        self.trace(graph, F(1, 2), {3}, [], [0, 1, 3, 1, 1, 4])
        world, tr, dag = self.trace(graph, F(1, 2), {3, 4}, [],
                                    [0, 1, 3, 1, 1, 4, 1, 0], success=False)
        before = list(world.log)
        self.assertFalse(tr.phase(dag, F(1, 2)))
        self.assertEqual(world.log, before)

    def test_shared_low_failure_retry_then_failed_crossing_retained_for_sibling(self):
        graph = Graph(6, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (2, 4, 1),
                          (0, 2, 2), (3, 5, 3), (4, 5, 3)])
        self.trace(graph, F(1, 2), {1, 5}, [0, 0], [0, 1, 0, 4, 2, 5, 2, 4, 4, 3, 6])

    def test_unequal_lengths_frozen_heights_dominate_real_distance(self):
        graph = Graph(4, [(0, 1, 4), (1, 2, 3), (0, 2, 1), (2, 3, 2)])
        world, _, dag = self.trace(graph, 1, {1}, [], [0, 1, 0, 2, 3])
        self.assertEqual((dag.h[2], dag.L), (7, 9))
        self.assertEqual(world.length, 11)
        self.assertLess(world.length, dag.L + 2 * dag.h[1])

    def test_invalid_threshold_restart_and_invalid_reversal(self):
        graph = chain([1, 2])
        dag = prepare(graph, 0, 2)
        tr = LayeredTraveller(graph, 0, 2, self.fail, bitsource=Words())
        for p in (None, 0, -1, F(3, 2), True, False, 0.5, "1/3"):
            with self.subTest(p=p), self.assertRaises(ValueError):
                tr.phase(dag, p)
        _, tr, dag = self.trace(graph, 1, set(), [], [0, 1])
        with self.assertRaises(ValueError):
            tr.phase(dag, 1)
        outcomes = iter([True, False, False])
        tr = LayeredTraveller(graph, 0, 2, lambda e: next(outcomes), bitsource=Words())
        with self.assertRaises(ValueError):
            tr.phase(dag, 1)

    def test_deep_chain_uses_no_python_recursion_for_splits_or_routes(self):
        n = 1010
        graph = chain([1] * (n - 1))
        self.trace(graph, F(1, n - 1), set(), [0] * (n - 2), range(n - 1))


class Navigation(unittest.TestCase):
    def test_shortest_exhaustion_replans_but_explicit_exhaustion_stops(self):
        graph = Graph(5, [(0, 1, 1), (1, 4, 2), (2, 0, 1), (4, 2, 2),
                          (3, 0, 2), (3, 4, 3)])
        closed = {1, 3}
        arcs = [(0, 0), (1, 1), (2, 0), (3, 2)]
        for exact in (False, True):
            for seed in (0, 47, 93):
                with self.subTest(exact=exact, seed=seed):
                    world = simulate(graph, 0, 4, closed, seed, strategy=navigate, exact=exact)
                    self.assertEqual(world.position, 4)
                    self.assertEqual(audit(graph, 0, 4, closed, world.log), 9)
                    self.assertEqual(world.log[-2:], [(4, True), (5, True)])
                    replay(graph, 0, 4, world.log, seed, strategy=navigate, exact=exact)
                    denied = World(graph, 0, 4, closed)
                    with self.assertRaisesRegex(ValueError, "(?i)promise"):
                        navigate(graph, 0, 4, denied.attempt, arcs=arcs,
                                 bitsource=Random(seed), exact=exact)
                    self.assertEqual(denied.position, 0)
                    self.assertEqual(denied.log, world.log[:-2])

    def test_no_survivor_after_multiple_distinct_lengths(self):
        graph = Graph(3, [(0, 2, 1), (0, 1, 1), (1, 2, 1), (0, 2, 3)])
        world = World(graph, 0, 2, {0, 2, 3})
        with self.assertRaises(ValueError):
            navigate(graph, 0, 2, world.attempt, bitsource=Random(4))
        self.assertEqual(world.position, 0)
        self.assertEqual(world.log, [(0, False), (1, True), (2, False), (1, True), (3, False)])

    def test_threshold_draw_then_independent_split_bits(self):
        graph = chain([15, 3, 2])
        for exact, draws in ((False, [(5, 20), (1, 1), (1, 0)]),
                             (False, [(5, 21), (1, 1)]),
                             (True, [(2, 3), (2, 1), (1, 0), (1, 1)]),
                             (True, [(2, 3), (2, 2), (1, 0)])):
            with self.subTest(exact=exact, draws=draws):
                world = World(graph, 0, 3, set())
                rng = Words(*draws)
                navigate(graph, 0, 3, world.attempt, exact=exact, bitsource=rng)
                self.assertEqual(world.log, [(0, True), (1, True), (2, True)])
                rng.exhausted()
