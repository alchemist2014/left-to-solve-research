"""Public behavior and exact physical walks for all three graph-cell policies."""

from fractions import Fraction as F
from random import Random
from unittest import TestCase

from ctp import cells
from ctp.graph import Graph
from ctp.sim import World, audit, replay, simulate


MODES = ("additive", "history", "prefix")
PILOT_BITS = {"additive": 30, "prefix": 80}


class Tape:
    """Require every word to be read at the prescribed width, in order."""

    def __init__(self, words=()):
        self.words = tuple(words)
        self.count = 0

    def getrandbits(self, width):
        if self.count >= len(self.words):
            raise AssertionError(("unexpected draw", self.count, width))
        expected, word = self.words[self.count]
        if width != expected or not 0 <= word < 1 << width:
            raise AssertionError(("wrong draw", self.count, width, expected, word))
        self.count += 1
        return word


def events(world, kind):
    return [event[1:] for event in world.notes if event[0] == kind]


class PublicInterface(TestCase):
    def test_reject_bad_inputs_before_randomness_or_steps(self):
        g = Graph(3, [(0, 1, 1), (1, 2, 1)])
        for s, t in ((False, 2), (0, True), (0, 3), (-1, 2)):
            with self.subTest(s=s, t=t), self.assertRaises(ValueError):
                cells.navigate(g, s, t, self.fail, bitsource=Tape())
        for mode in ("", None, 1, "restart"):
            with self.subTest(mode=mode), self.assertRaises(ValueError):
                cells.navigate(g, 0, 2, self.fail, mode=mode, bitsource=Tape())
        for bad in (-1, 2, 1, False, 0.0, "0", None):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                cells.navigate(
                    g, 0, 2, self.fail, source_closed=(bad,), bitsource=Tape()
                )
        with self.assertRaises(TypeError):
            cells.navigate(g, 0, 2, self.fail, k=0, bitsource=Tape())

    def test_bad_id_cannot_be_hidden_by_set_deduplication(self):
        g = Graph(2, [(0, 1, 1), (0, 1, 1)])
        with self.assertRaises(ValueError):
            cells.navigate(
                g, 0, 1, self.fail, source_closed=(0, False), bitsource=Tape()
            )

    def test_trivial_trip_uses_no_randomness_or_steps(self):
        for mode in MODES:
            cells.navigate(Graph(1, []), 0, 0, self.fail, bitsource=Tape(), mode=mode)

    def test_no_initial_route_or_no_open_source_arm(self):
        for mode in MODES:
            for g, closed in (
                (Graph(3, [(0, 0, 1), (0, 1, 1)]), ()),
                (Graph(3, [(2, 0, 1), (1, 0, 1)]), (0,)),
            ):
                with (
                    self.subTest(mode=mode, closed=closed),
                    self.assertRaises(ValueError),
                ):
                    cells.navigate(
                        g,
                        0,
                        2,
                        self.fail,
                        source_closed=closed,
                        mode=mode,
                        bitsource=Tape(),
                    )

    def test_missing_source_observation_fails_when_attempted(self):
        g = Graph(2, [(1, 0, 1), (0, 1, 100)])
        for mode in MODES:
            world = World(g, 0, 1, {0})
            with self.assertRaisesRegex(ValueError, "source"):
                cells.navigate(g, 0, 1, world.attempt, mode=mode, bitsource=Random(4))
            self.assertEqual(world.log, [(0, False)])

    def test_no_surviving_route_returns_to_source_before_error(self):
        g = Graph(3, [(0, 1, 1), (1, 2, 1), (2, 1, 1)])
        for mode in MODES:
            world = World(g, 0, 2, {1, 2})
            with self.assertRaisesRegex(ValueError, "route"):
                cells.navigate(g, 0, 2, world.attempt, mode=mode, bitsource=Random(1))
            self.assertEqual(world.position, 0)
            self.assertEqual(
                world.log,
                [(0, True), (1, False), (0, True), (0, True), (2, False), (0, True)],
            )

    def test_retraced_edge_cannot_change_state(self):
        g = Graph(3, [(0, 1, 1), (1, 2, 1)])
        for mode in MODES:
            calls = []

            def attempt(edge):
                calls.append(edge)
                return len(calls) == 1

            with self.assertRaisesRegex(ValueError, "changed"):
                cells.navigate(g, 0, 2, attempt, mode=mode, bitsource=Random(8))
            self.assertEqual(calls, [0, 1, 0])

    def test_default_is_additive_without_a_public_bound(self):
        g = Graph(3, [(0, 1, 1), (1, 2, 1), (1, 2, 1)])
        default = simulate(g, 0, 2, {1}, 7, strategy=cells.navigate)
        explicit = simulate(g, 0, 2, {1}, 7, strategy=cells.navigate, mode="additive")
        self.assertEqual(default.log, explicit.log)
        self.assertEqual(default.notes, explicit.notes)
        self.assertTrue(default.notes)
        # The two bridge policies can produce identical walks and notes.
        # This first installation coin distinguishes the additive default.
        tape = Tape([(2, 0), (1, 0), (30, 1)])
        fixture = World(g, 0, 2, {1})
        cells.navigate(g, 0, 2, fixture.attempt, bitsource=tape)
        self.assertEqual(tape.count, 3)
        world = World(g, 0, 2, {1})
        cells.navigate(g, 0, 2, world.attempt)
        self.assertEqual(world.log, default.log)


class PhysicalWalks(TestCase):
    def test_cycle_retries_tie_broken_path_and_ignores_irrelevant_arms(self):
        # Two equally short continuations. The first fails at the far end.
        # A closed direct arm, loops and the other component cannot be tried.
        edges = [
            (1, 0, 1),
            (2, 1, 1),
            (2, 4, 1),
            (1, 3, 1),
            (4, 3, 1),
            (4, 0, 2),
            (0, 0, 1),
            (2, 2, 1),
            (0, 5, 1),
            (5, 6, 1),
        ]
        for scale in (1, F(1, 7), F(1 << 160, 3)):
            g = Graph(7, [(u, v, w * scale) for u, v, w in edges])
            closed = {2, 5, 7, 9}
            for mode in MODES:
                with self.subTest(mode=mode, scale=scale):
                    opts = dict(strategy=cells.navigate, mode=mode, source_closed=(5,))
                    world = simulate(g, 0, 4, closed, 8, **opts)
                    self.assertEqual(
                        [a.edge for a in world.log], [0, 1, 2, 1, 0, 0, 3, 4]
                    )
                    self.assertEqual(audit(g, 0, 4, closed, world.log), world.length)
                    self.assertEqual(F(world.length, g.scale), 7 * scale)
                    replay(g, 0, 4, world.log, 8, **opts)

    def test_parallel_source_arms_keep_distinct_ids_in_both_directions(self):
        g = Graph(2, [(1, 0, 1), (0, 1, 2), (1, 0, 100)])
        for s, t in ((0, 1), (1, 0)):
            for mode in MODES:
                opts = dict(strategy=cells.navigate, mode=mode, source_closed=(0,))
                world = simulate(g, s, t, {0}, 5, **opts)
                self.assertEqual(world.log, [(1, True)])
                replay(g, s, t, world.log, 5, **opts)

    def test_indistinguishable_outcomes_produce_identical_prefixes(self):
        g = Graph(3, [(0, 1, 2)] + [(1, 2, 1)] * 4)
        for mode in MODES:
            prefixes = []
            for closed in ({1, 2}, {1, 2, 3}):
                world = World(g, 0, 2, closed)
                rng = Random(12)
                seen = []

                def attempt(edge):
                    seen.append((edge, rng.getstate()))
                    return world.attempt(edge)

                cells.navigate(g, 0, 2, attempt, bitsource=rng, mode=mode)
                prefixes.append(seen)
            left, right = prefixes
            self.assertEqual([e for e, _ in left], [0, 1, 0, 0, 2, 0, 0, 3])
            self.assertEqual(left, right[: len(left)])

    def test_deep_tree_uses_no_python_recursion(self):
        n = 1501
        g = Graph(n + 1, [(i + 1, i, 1) for i in range(n)])
        for mode in MODES:
            world = simulate(g, 0, n, (), 0, strategy=cells.navigate, mode=mode)
            self.assertEqual(world.length, n)
            self.assertEqual([a.edge for a in world.log], list(range(n)))


def star(fares):
    """Two-hop arms, in index order with zero reversals. Arm i costs fares[i]."""
    n = len(fares)
    # The first DFS child of t has the lowest incoming ID and moves to the end.
    arms = [(0, i + 2, price - 1) for i, price in enumerate(fares)]
    links = [(v, 1, 1) for v in (n + 1, *range(2, n + 1))]
    return Graph(n + 2, arms + links)


class ScriptedWalk(TestCase):
    def walk(self, g, blocked, words, mode="additive", source_closed=()):
        """Audit and replay a physical walk without any hidden-world input."""
        world = World(g, 0, 1, blocked)

        def run(graph, s, t, attempt, *, bitsource=None, notes=None):
            tape = Tape(words)
            cells.navigate(
                graph,
                s,
                t,
                attempt,
                source_closed=source_closed,
                mode=mode,
                bitsource=tape,
                notes=notes,
            )
            self.assertEqual(tape.count, len(words))

        run(g, 0, 1, world.attempt, notes=world.notes)
        self.assertEqual(audit(g, 0, 1, blocked, world.log), world.length)
        replay(g, 0, 1, world.log, 0, strategy=run)
        return world


class SharedRules(ScriptedWalk):
    def test_wide_parallel_tie_uses_one_block_reversal(self):
        g = Graph(2, [(0, 1, 1)] * 10_001)
        for mode in MODES:
            words = [(1, 0), (1, 1)]
            if mode != "history":
                words.append((PILOT_BITS[mode], 1))
            world = self.walk(g, set(), words, mode)
            self.assertEqual(world.log, [(10_000, True)])

    def test_low_order_with_one_shared_cycle_flip_and_a_separate_bridge_flip(self):
        # The 2-4 child points back to the root. It follows arm 6 in base order.
        g = Graph(
            5,
            [
                (1, 2, 1),
                (2, 3, 1),
                (2, 4, 1),
                (4, 1, 1),
                (3, 0, 1),
                (3, 0, 2),
                (2, 0, 1),
                (4, 0, 1),
                (1, 0, 1),
            ],
        )
        for root, child, order in (
            (0, 0, (8, 4, 5, 6, 7)),
            (1, 0, (7, 6, 4, 5, 8)),
            (0, 1, (8, 5, 4, 6, 7)),
            (1, 1, (7, 6, 5, 4, 8)),
        ):
            words = [(3, 0), (1, root), (1, child)]
            world = self.walk(g, set(), words, "history")
            self.assertEqual(events(world, "round"), [(1, order)])
            self.assertEqual(world.log, [(8, True)])

    def test_shift_size_excludes_loops_other_components_and_all_source_edges(self):
        g = Graph(
            5,
            [
                (0, 2, 2),
                (2, 1, 1),
                (0, 3, 1),
                (3, 4, 1),
                (0, 1, 1),
                (1, 1, 1),
                (0, 0, 1),
                (2, 2, 1),
            ],
        )
        world = self.walk(g, {3, 4}, [(1, 1), (1, 0), (1, 1)], "history", (4,))
        self.assertEqual(events(world, "round"), [(F(9, 2), (0,))])
        self.assertEqual(world.log, [(0, True), (1, True)])

    def test_all_shifts_and_equality_at_the_first_cap(self):
        g = star([64, 100])
        for mode in MODES:
            for shift in range(4):
                with self.subTest(mode=mode, shift=shift):
                    caps = [64 * F(5, 4) ** shift]
                    words = [(2, shift)] + [(1, 0)] * 3
                    words += (
                        [(2, 0)]
                        if mode == "history"
                        else [(PILOT_BITS[mode], 1), (16, 0)]
                    )
                    if shift < 2:
                        caps.append(caps[0] * F(5, 4) ** 4)
                        words += [(1, 1)] * 3
                    if mode != "history":
                        words.append((PILOT_BITS[mode] + (0 if shift < 2 else 2), 1))
                    world = self.walk(g, {3}, words, mode)
                    self.assertEqual([a.edge for a in world.log], [0, 3, 0, 1, 2])
                    self.assertEqual([t for t, _ in events(world, "round")], caps)
                    if shift < 2:
                        self.assertEqual(events(world, "round")[-1][1], (1, 0))
                        self.assertEqual(events(world, "block"), [(1, 1), (1, 1)])

    def test_empty_caps_advance_on_the_original_grid_without_more_draws(self):
        g = star([2, 1 << 120])
        words = [(2, 0)] + [(1, 0)] * 3 + [(2, 0)] + [(1, 0)] * 3
        world = self.walk(g, {3}, words, "history")
        cap = 2
        while cap < 1 << 120:
            cap *= F(5, 4) ** 4
        self.assertEqual(events(world, "round"), [(2, (0, 1)), (cap, (0, 1))])
        self.assertEqual(events(world, "block"), [(1, 1), (1, 1)])

    def test_only_the_last_parallel_deletion_is_a_current_bridge(self):
        g = Graph(3, [(0, 2, 2)] + [(2, 1, 1)] * 3 + [(0, 1, 3)])
        words = [(2, 0), (1, 1)]
        history = self.walk(g, {1, 2, 3}, words + [(2, i) for i in range(3)], "history")
        add = self.walk(g, {1, 2, 3}, words + [(30, 1), (16, 0), (32, 1)])
        for world in (history, add):
            self.assertEqual(events(world, "round"), [(3, (0, 4))])
            self.assertEqual(
                events(world, "failure"), [(1, False, 2), (2, False, 2), (3, True, 2)]
            )
        self.assertEqual(
            events(history, "record"), [(0, F(2, 3), F(i, 4)) for i in range(1, 4)]
        )
        self.assertEqual(events(add, "record"), [(0, 1, F(1, 65536))])
        self.assertEqual(events(history, "block"), [(1, 1), (2, F(2, 3)), (4, F(2, 3))])
        self.assertEqual(events(add, "block"), [(1, 1), (2, 1)])

    def test_additive_uses_minimum_over_the_remaining_shortest_tree_component(self):
        # After the first failure, the arm's site is 19 from t. The component
        # also contains 3, exactly 11 away. The whole current route costs 21.
        for detour in (11, 12):
            g = Graph(4, [(0, 2, 2), (2, 3, 8), (3, 1, 1), (3, 1, detour)])
            for mode in MODES:
                with self.subTest(mode=mode, detour=detour):
                    new_round = mode == "history" or detour > 11
                    words = [(2, 0), (1, 0), (1, 1)]
                    words += [(2, 3)] if mode == "history" else [(PILOT_BITS[mode], 1)]
                    if new_round:
                        words.extend([(1, 1), (1, 0)])
                        if mode != "history":
                            words.append((PILOT_BITS[mode], 1))
                    world = self.walk(g, {2}, words, mode)
                    caps = [11] + ([11 * F(5, 4) ** 4] if new_round else [])
                    self.assertEqual([t for t, _ in events(world, "round")], caps)
                    self.assertEqual(events(world, "failure"), [(2, False, 10)])
                    self.assertEqual(
                        events(world, "choose")[-1][-2:], (F(11, caps[-1]), 10 + detour)
                    )
                    self.assertEqual(
                        [a.edge for a in world.log], [0, 1, 2, 1, 0, 0, 1, 3]
                    )

    def test_first_arm_at_exact_tolerance_and_a_rational_hair_above(self):
        # A direct parallel pair with q=2/3 in units of the cap T=3/2.
        for mode, cutoff in (
            ("history", 1 + F(3, 8) + F(1, 6 * (1 << 20))),
            ("additive", 1 + F(5, 48)),
            ("prefix", 1 + F(5, 48)),
        ):
            for extra, selected in ((0, 0), (F(1, 1 << 200), 1)):
                with self.subTest(mode=mode, extra=extra):
                    g = Graph(2, [(0, 1, cutoff + extra), (0, 1, 1)])
                    words = [(1, 1), (1, 0)]
                    if mode != "history":
                        words.append((PILOT_BITS[mode], 1))
                    world = self.walk(g, set(), words, mode)
                    self.assertEqual(world.log, [(selected, True)])
