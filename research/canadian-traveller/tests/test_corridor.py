"""Promoted road trials, exact threshold feasibility and finite-bit sampling."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
import unittest

from ctp.corridor import certificate, corridor_feasible, corridor_thresholds, navigate
from ctp.graph import Graph
from ctp.layered import LayeredTraveller, prepare, thresholds
from ctp.sim import World, audit, replay, simulate
from tests.test_layered import Words, chain, forward


def mixed():
    # At p=1, vertex 2 has one promoted exit and one low continuation.
    # At p=1/2 both exits are promoted. Their common origin has two approaches.
    return Graph(5, [(0, 1, 1), (1, 2, 1), (0, 2, 2), (2, 4, 4),
                     (2, 3, 1), (3, 4, 3), (3, 4, 3)])


class PromotedPhase(unittest.TestCase):
    def trace(self, graph, p, closed, coins, expected, *, success=True):
        t = graph.n - 1
        dag = prepare(graph, 0, t, arcs=forward(graph))
        world = World(graph, 0, t, closed)
        rng = Words(*((1, c) for c in coins))
        tr = LayeredTraveller(graph, 0, t, world.attempt, bitsource=rng, notes=world.notes)
        self.assertIs(tr.phase(dag, p, corridors=True), success)
        self.assertEqual(world.log, [(e, e not in closed) for e in expected])
        self.assertEqual(tr.known, set(expected) & closed)
        self.assertEqual(tr.pos, world.position)
        if success:
            self.assertEqual(world.position, t)
            self.assertEqual(audit(graph, 0, t, closed, world.log), world.length)
        else:
            self.assertEqual(world.position, 0)
            before = list(world.log)
            self.assertFalse(tr.phase(dag, p, corridors=True))
            self.assertEqual(world.log, before)
        rng.exhausted()
        return world

    def test_forced_corridor_starts_at_source_even_at_cut_one(self):
        graph = chain([6, 2, 1, 1])
        self.trace(graph, 1, set(), [1, 0, 1, 1], [0, 1, 2, 3])
        self.trace(graph, 1, {2}, [0] * 4, [0, 1, 2, 1, 0], success=False)

        # Existing callers retain the original low-prefix rule.
        world = World(graph, 0, 4, set())
        tr = LayeredTraveller(graph, 0, 4, world.attempt, bitsource=Words())
        self.assertTrue(tr.phase(prepare(graph, 0, 4), 1))
        self.assertEqual(world.length, 10)

    def test_mixed_exits_shared_prefix_and_retry_at_same_origin(self):
        self.trace(mixed(), 1, {1, 3, 5}, [0, 0, 0],
                   [0, 1, 0, 2, 3, 2, 2, 4, 5, 4, 2, 2, 4, 6])
        # A low failure removes both approaches via 4. Exit 3 still works.
        self.trace(mixed(), 1, {4}, [1, 0], [0, 1, 4, 1, 0, 0, 1, 3])

    def test_equality_allows_local_finish_off_grid_requires_full_rewind(self):
        self.trace(mixed(), F(1, 2), {5}, [1, 0], [0, 1, 4, 5, 6])
        self.trace(mixed(), F(1, 2) + F(1, 10**100), {5}, [1, 0, 0],
                   [0, 1, 4, 5, 4, 1, 0, 0, 1, 4, 6])
        self.trace(mixed(), F(1, 2), {5, 6}, [1, 0],
                   [0, 1, 4, 5, 6, 4, 1, 0, 0, 1, 3])

    def test_more_boundary_arcs_than_vertices_or_python_recursion_limit(self):
        count = 1010
        graph = Graph(2, [(0, 1, 1)] * count)
        self.trace(graph, 1, set(), [1] * count, [count - 1])


def grid(n, multiplicities=None):
    copies = multiplicities if multiplicities is not None else [2] * n
    graph = Graph(n + 1, [(i, i + 1, 1) for i, c in enumerate(copies) for _ in range(c)])
    return prepare(graph, 0, n)


def fork():
    # Heights 0,6,8,9,10. The only positive-tail deadlines are 8 and 10.
    return Graph(5, [(0, 1, 6), (1, 2, 2), (2, 3, 1), (2, 3, 1), (3, 4, 1)])


def doubled_prices(rows, words):
    """Per-ID numerators in units of 1/(2 * number of words) of a graph unit."""
    return [2 * len(words) * x - sum(min(x, q) for q in words if q <= d)
            for x, d in rows]


class Thresholds(unittest.TestCase):
    def check_law(self, dag, bits, rows):
        law = corridor_thresholds(dag, bits=bits)
        self.assertEqual(law.bits, bits)
        self.assertEqual(len(law.levels), len(law.counts))
        self.assertEqual(list(law.levels), sorted(set(law.levels)))
        self.assertIn(type(law.cap), (int, F))
        words = []
        for q, count in zip(law.levels, law.counts):
            self.assertIn(type(q), (int, F))
            self.assertIn(q * dag.L, {d for _, d in rows})
            self.assertIs(type(count), int)
            self.assertGreaterEqual(count, 0)
            for _ in range(count):
                rng = Words((bits, len(words))) if bits else Words()
                self.assertEqual(law.draw(rng), q)
                rng.exhausted()
                words.append(int(q * dag.L))
        size = 1 << bits
        self.assertEqual(len(words), size)
        prices = sorted(doubled_prices(rows, words), reverse=True)
        # Include every integer height, even ones that are not deadlines.
        best = min(max(doubled_prices(rows, w))
                   for w in combinations_with_replacement(range(1, dag.L + 1), size))
        self.assertEqual(prices[0], best)
        self.assertEqual(law.cap, F(best, 2 * size * dag.L))
        self.assertIs(corridor_feasible(dag, law.cap, bits=bits), True)
        for drop in (1, F(1, 10**50)):
            self.assertIs(corridor_feasible(dag, (best - drop) * F(1, 2 * size * dag.L),
                                            bits=bits), False)
        for k in range(len(dag.arcs) + 2):
            self.assertEqual(certificate(dag, k, bits=bits),
                             dag.L + F(sum(prices[:k]), size))

    def test_all_unary_and_parallel_continuations_on_six_layers(self):
        for copies in product((1, 2), repeat=5):
            dag = grid(6, (1,) + copies)
            # Scan each physical road's suffix directly to the next fork.
            rows = [(i, next((j for j in range(i + 1, 6) if copies[j - 1] > 1), 6))
                    for i, count in enumerate(copies, 1) for _ in range(count)]
            for bits in range(3):
                with self.subTest(copies=copies, bits=bits):
                    self.check_law(dag, bits, rows)
            old = thresholds(dag)
            law = corridor_thresholds(dag)
            self.assertEqual(law.bits, old.bits)
            self.assertLessEqual(law.cap, old.rounded_cap)

    def test_dominated_rows_and_same_tail_different_deadlines_still_count(self):
        # The 5/8 row is dominated by 6/7. The shortcut from 1 to 5 is
        # shorter than its height difference. Dead spurs cannot create a fork.
        graph = Graph(8, [(0, 1, 6), (1, 2, 1), (2, 6, 3), (2, 6, 3),
                          (0, 3, 5), (3, 4, 3), (4, 6, 2), (4, 6, 2),
                          (0, 5, 9), (5, 6, 1), (1, 5, 1), (5, 7, 100)])
        dag = prepare(graph, 0, 6, arcs=reversed(forward(graph)))
        rows = [(6, 7), (7, 10), (7, 10), (5, 8), (8, 10), (8, 10), (9, 10), (6, 10)]
        for bits in range(3):
            self.check_law(dag, bits, rows)

    def test_exact_feasibility_is_distinct_from_any_fixed_width(self):
        # At mass w on 8/10 the two binding charges are (12-6w)/20 and
        # (9+w)/20. The intersection has w=3/7 and cap 33/70.
        dag = prepare(fork(), 0, 4)
        cap = F(33, 70)
        self.assertTrue(corridor_feasible(dag, cap))
        self.assertFalse(corridor_feasible(dag, cap - F(1, 10**100)))
        self.assertFalse(corridor_feasible(dag, cap, bits=80))
        for bits, expected in ((0, F(1, 2)), (1, F(19, 40)), (2, F(19, 40))):
            self.assertEqual(corridor_thresholds(dag, bits=bits).cap, expected)

    def test_grid_boundary_for_deterministic_dyadic_and_rational_thresholds(self):
        half = F(1, 2)
        for n in range(1, 12):
            dag = grid(n)
            with self.subTest(n=n):
                self.assertEqual(corridor_feasible(dag, half), n <= 10)
                self.assertEqual(corridor_thresholds(dag).cap <= half, n <= 10)
                for bits, limit in ((0, 8), (1, 9), (2, 9), (3, 10)):
                    self.assertEqual(corridor_feasible(dag, half, bits=bits), n <= limit)
        self.check_law(grid(10), 3, [(i, i + 1) for i in range(1, 10) for _ in range(2)])

    def test_exact_scaled_lengths_beyond_float_range(self):
        big = 10**400
        graph = chain([F(big, 3), F(1, 7)])
        dag = prepare(graph, 0, 2)
        cap = F(7 * big, 2 * (7 * big + 3))
        self.assertEqual(corridor_thresholds(dag).cap, cap)
        self.assertTrue(corridor_feasible(dag, cap))
        self.assertFalse(corridor_feasible(dag, cap - F(1, 10**410)))
        self.assertEqual(certificate(dag, 2), 14 * big + 3)

    def test_empty_and_zero_tail_profiles_take_no_threshold_bits(self):
        graph = Graph(2, [(0, 1, 3), (1, 0, 3)])
        for t in (0, 1):
            dag = prepare(graph, 0, t)
            for bits in (None, 0, 3):
                law = corridor_thresholds(dag, bits=bits)
                self.assertFalse(law.levels)
                self.assertFalse(law.counts)
                self.assertEqual((law.bits, law.cap, law.draw(Words())), (0, 0, 1))
                self.assertTrue(corridor_feasible(dag, 0, bits=bits))
                self.assertEqual(certificate(dag, 3, bits=bits), dag.L)
        navigate(graph, 0, 0, self.fail, bitsource=Words())
        world = World(graph, 0, 1, {0})
        rng = Words((1, 0), (1, 1))
        navigate(graph, 0, 1, world.attempt, bits=3, bitsource=rng)
        rng.exhausted()
        self.assertEqual(world.log, [(0, False), (1, True)])

    def test_bad_width_budget_cap_and_random_word(self):
        dag = prepare(fork(), 0, 4)
        for bad in (-1, False, True, 1.5, F(1), "2"):
            for fn, args in ((corridor_thresholds, ()), (corridor_feasible, (1,)),
                             (certificate, (1,))):
                with self.subTest(fn=fn, bad=bad), self.assertRaises(ValueError):
                    fn(dag, *args, bits=bad)
            with self.assertRaises(ValueError):
                certificate(dag, bad)
        for bad in (None, True, False, 0.5, "1/2"):
            with self.assertRaises(ValueError):
                corridor_feasible(dag, bad)
        law = corridor_thresholds(dag, bits=2)
        for bad in (-1, 4, True, F(1), None):
            with self.assertRaises(ValueError):
                law.draw(Words((2, bad)))


class Navigation(unittest.TestCase):
    def test_threshold_word_precedes_fresh_split_bits_and_changes_walk(self):
        graph = fork()
        short = [0, 1, 2, 3, 4]
        long = [0, 1, 2, 1, 0, 0, 1, 3, 4]
        for bits, word, p, expected in ((0, None, F(4, 5), short),
                                        (2, 1, F(4, 5), short), (2, 2, 1, long)):
            with self.subTest(bits=bits, word=word):
                world = World(graph, 0, 4, {2})
                initial = [(bits, word)] if bits else []
                rng = Words(*initial, (1, 0), (1, 0), (1, 0))
                navigate(graph, 0, 4, world.attempt, arcs=iter(forward(graph)),
                         bits=bits, bitsource=rng, notes=world.notes)
                rng.exhausted()
                self.assertIn(("phase", 10, p), world.notes)
                self.assertEqual(world.log, [(e, e != 2) for e in expected])
                self.assertEqual(audit(graph, 0, 4, {2}, world.log), world.length)

    def test_promoted_final_links_attain_one_blocker_certificate(self):
        graph = Graph(3, [(0, 1, 9), (1, 2, 1), (1, 2, 1)])
        dag = prepare(graph, 0, 2)
        lengths = []
        for coin in (0, 1):
            world = World(graph, 0, 2, {1})
            rng = Words((1, coin), (1, 0))
            navigate(graph, 0, 2, world.attempt, bits=0, bitsource=rng)
            rng.exhausted()
            lengths.append(audit(graph, 0, 2, {1}, world.log))
        self.assertEqual(lengths, [28, 10])
        self.assertEqual(certificate(dag, 1, bits=0), F(sum(lengths), 2))

    def test_shortest_replans_explicit_plan_stops_and_no_survivor_fails(self):
        graph = Graph(3, [(0, 1, 1), (2, 1, 2), (2, 0, 4)])
        world = simulate(graph, 0, 2, {1}, 13, strategy=navigate)
        prefix = [(0, True), (1, False), (0, True)]
        self.assertEqual(world.log, prefix + [(2, True)])
        self.assertEqual(audit(graph, 0, 2, {1}, world.log), 6)
        replay(graph, 0, 2, world.log, 13, strategy=navigate)
        self.assertEqual([n[1] for n in world.notes if n[0] == "phase"], [3, 4])

        denied = World(graph, 0, 2, {1})
        with self.assertRaisesRegex(ValueError, "(?i)promise"):
            navigate(graph, 0, 2, denied.attempt, arcs=[(0, 0), (1, 1)],
                     bits=0, bitsource=Words((1, 0), (1, 0)))
        self.assertEqual(denied.log, prefix)
        self.assertEqual(denied.position, 0)

        blocked = World(graph, 0, 2, {1, 2})
        with self.assertRaises(ValueError):
            navigate(graph, 0, 2, blocked.attempt, bits=0,
                     bitsource=Words((1, 0), (1, 0), (1, 1)))
        self.assertEqual(blocked.log, prefix + [(2, False)])
        self.assertEqual(blocked.position, 0)
