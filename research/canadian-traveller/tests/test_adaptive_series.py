"""Exact walks and fair-bit scripts for the history-dependent TTSP policy."""

from fractions import Fraction as F
from unittest import TestCase

from checks.series_cases import example
from ctp import adaptive_series as policy
from ctp.graph import Graph
from ctp.guard import restart
from ctp.sim import World, audit, replay, simulate


M = 1 << 20


def events(world, kind):
    return [item for item in world.notes if item[0] == kind]


class Tape:
    """A finite sequence of independent words. A wrong width fails at its first use."""

    def __init__(self, words=()):
        self.words = tuple(words)
        self.count = 0

    def getrandbits(self, width):
        if self.count == len(self.words):
            raise AssertionError(("unexpected draw", self.count, width))
        expected, value = self.words[self.count]
        if width != expected or not 0 <= value < (1 << width):
            raise AssertionError(("wrong draw", self.count, width, expected, value))
        self.count += 1
        return value


class Parameters(TestCase):
    def test_cutoff_and_exact_roots(self):
        for k in range(31):
            self.assertIsNone(policy.parameters(k))
        cfg = policy.parameters(31)
        self.assertEqual(
            (cfg.n, cfg.tiers, cfg.quota, cfg.rate, cfg.bits, cfg.grid_bits, cfg.scale),
            (2, 4, 8, 48, 20, 2, F(1)),
        )
        for size in (32, 33, 242, 243, 244, 32768, 32769, 10**36, (1 << 1200) + 1):
            with self.subTest(size=size):
                cfg = policy.parameters(size - 1)
                ell = (2 * size - 1).bit_length()
                scale = F(max(ell, 16), 16)
                self.assertEqual(cfg.scale, scale)
                self.assertLessEqual(cfg.n**5 * scale**6, size)
                self.assertGreater((cfg.n + 1) ** 5 * scale**6, size)
                self.assertEqual(cfg.tiers, cfg.n**2)
                self.assertEqual(cfg.quota, (size - 1) // cfg.tiers + 1)
                self.assertEqual(cfg.rate, 8 * ell)
                self.assertEqual(cfg.bits, (size**4 - 1).bit_length())
                self.assertEqual(cfg.grid_bits, (cfg.tiers - 1).bit_length())
        self.assertEqual(
            [policy.parameters(k).n for k in (241, 242, 32767, 32768)], [2, 3, 8, 7]
        )

    def test_signal_ceiling_clipping_and_disconnection(self):
        cfg = policy.parameters(31)
        self.assertEqual(cfg.signal(100, None), M)
        self.assertEqual(cfg.signal(100, 0), 0)
        self.assertEqual(cfg.signal(48, 1), M)
        self.assertEqual(cfg.signal(47, 1), M)
        self.assertEqual(cfg.signal(144, 1), (M + 2) // 3)
        self.assertEqual(cfg.signal(F(3, 2), F(1, 64)), M // 2)
        self.assertEqual(cfg.signal(48 * M + 1, 1), 1)
        self.assertEqual(cfg.signal(48 * M - 1, 1), 2)


class PublicInterface(TestCase):
    def test_invalid_bounds_fail_before_sampling_or_moving(self):
        graph = Graph(2, [(0, 1, 1)] * 31)
        for bound in (-1, True, False, 0.0, F(31), "32", [], None):
            with self.subTest(bound=bound):
                with self.assertRaises(ValueError):
                    policy.parameters(bound)
                if bound is not None:
                    with self.assertRaises(ValueError):
                        policy.navigate(
                            graph, 0, 1, self.fail, k=bound, bitsource=Tape()
                        )

    def test_malformed_table_and_graph_rejected_before_fallback_or_travel(self):
        root, graph, table = example(("P", *([1] * 31)))
        s, t = root.s, root.t
        bad = [
            [],
            False,
            table[:-1],
            table[::-1],
            table + (table[-1],),
            (table[1],) + table[1:],
            table[:-1] + (("P", s, t, (0, 0)),),
            table[:-1] + (("P", s, t, (False, *range(1, 31))),),
            table[:-1] + (("S", s, t, tuple(range(31))),),
        ]
        roads = [(0, 1, 1), (1, 3, 1), (0, 2, 1), (2, 3, 1), (1, 2, 1)]
        bridge = Graph(4, roads + [(0, 1, 1)] * 26)
        for k in (0, 31):
            for expression in bad:
                with (
                    self.subTest(k=k, expression=expression),
                    self.assertRaises(ValueError),
                ):
                    policy.navigate(
                        graph,
                        s,
                        t,
                        self.fail,
                        k=k,
                        expression=expression,
                        bitsource=Tape(),
                    )
            with self.assertRaises(ValueError):
                policy.navigate(bridge, 0, 3, self.fail, k=k, bitsource=Tape())
            with self.assertRaises(ValueError):
                policy.navigate(graph, s, s, self.fail, k=k, bitsource=Tape())

    def test_restart_below_cutoff_and_after_edge_count_truncation(self):
        for size, bound in ((30, None), (30, 10**80), (31, 30)):
            graph = Graph(3, [(0, 1, 4)] + [(2, 1, 1)] * (size - 1))
            world = World(graph, 0, 2, {1, 2})
            policy.navigate(graph, 0, 2, world.attempt, k=bound, bitsource=Tape())
            baseline = simulate(graph, 0, 2, world.blocked, 0, strategy=restart)
            self.assertEqual(world.log, baseline.log)
            self.assertEqual(world.length, 21)

    def test_default_and_large_bound_use_edge_count(self):
        root, graph, table = example(("P", -1, *([1] * 30)))
        for bound in (None, 31, 10**80):
            tape = Tape([(2, 0), (1, 0), (20, 0), (20, 0)])
            world = World(graph, root.s, root.t, root.w.hidden)
            policy.navigate(
                graph,
                root.s,
                root.t,
                world.attempt,
                k=bound,
                bitsource=tape,
                expression=table,
            )
            self.assertEqual(tape.count, 4)
            self.assertEqual(world.log, [(0, False), (1, True)])

    def test_disconnected_residual_and_advertised_bound_violation(self):
        for size, message in ((31, "surviving"), (32, "blockage count")):
            root, graph, table = example(("P", *([-1] * size)))
            tape = Tape([(2, 0), (1, 0)] + [(20, 0)] * 62)
            world = World(graph, root.s, root.t, root.w.hidden)
            with self.assertRaisesRegex(ValueError, message):
                policy.navigate(
                    graph,
                    root.s,
                    root.t,
                    world.attempt,
                    k=31,
                    expression=table,
                    bitsource=tape,
                )
            self.assertEqual(world.log, [(e, False) for e in range(size)])
            self.assertEqual(tape.count, 64)

    def test_retraced_edge_cannot_change_state(self):
        root, graph, table = example(("P", ("S", 4, -1), *([5] * 29)))
        calls = []

        def attempt(edge):
            calls.append(edge)
            return len(calls) == 1

        tape = Tape([(2, 0), (1, 0), (20, 0), (20, 0)])
        with self.assertRaisesRegex(ValueError, "changed"):
            policy.navigate(
                graph, root.s, root.t, attempt, expression=table, bitsource=tape
            )
        self.assertEqual(calls, [0, 1, 0])

    def test_indistinguishable_prefixes(self):
        root, graph, table = example(("P", *([8] * 31)))
        observed = []
        for closed in ({0, 1}, {0, 1, 2}):
            world = World(graph, root.s, root.t, closed)
            tape = Tape([(2, 1), (1, 0)] + [(20, M - 1)] * 6)
            prefix = []

            def attempt(edge):
                prefix.append((edge, tape.count))
                return world.attempt(edge)

            policy.navigate(
                graph, root.s, root.t, attempt, expression=table, bitsource=tape
            )
            observed.append((prefix, world.log))
        self.assertEqual(observed[0][0], [(0, 2), (1, 4), (2, 6)])
        self.assertEqual(observed[0][0], observed[1][0][:3])
        self.assertEqual(observed[0][1][:2], observed[1][1][:2])
        self.assertNotEqual(observed[0][1][2], observed[1][1][2])

    def test_automatic_decomposition_and_replay_in_both_directions(self):
        graph = Graph(3, [(1, 0, 1)] * 16 + [(1, 2, 2)] * 15)
        blocked = set(range(8)) | set(range(16, 24))
        for s, t in ((0, 2), (2, 0)):
            for seed in range(4):
                world = simulate(graph, s, t, blocked, seed, strategy=policy.navigate)
                self.assertEqual(world.length, audit(graph, s, t, blocked, world.log))
                replay(graph, s, t, world.log, seed, strategy=policy.navigate)

    def test_deep_skew_series_does_not_require_python_recursion(self):
        size = 1501
        graph = Graph(size + 1, [(i + 1, i, 1) for i in range(size)])
        rows = [("E", i, i + 1, (i,)) for i in range(size)]
        for i in range(size - 2, -1, -1):
            rows.append(("S", i, size, (i, len(rows) - 1)))
        for table in (rows, None):
            world = simulate(
                graph, 0, size, [], 5, strategy=policy.navigate, k=31, expression=table
            )
            self.assertEqual(world.length, size)
            self.assertEqual([a.edge for a in world.log], list(range(size)))


class ExactWalks(TestCase):
    def walk(self, spec, words, ids, cost, *, k=31, settings=None, factor=1):
        root, graph, table = example(spec)
        if factor != 1:
            graph = Graph(graph.n, [(u, v, w * factor) for u, v, w in graph.edges])
        world = World(graph, root.s, root.t, root.w.hidden)

        def run(g, s, t, attempt, *, bitsource=None, notes=None):
            tape = Tape(words)
            if settings is None:
                policy.navigate(
                    g, s, t, attempt, expression=table, k=k, bitsource=tape, notes=notes
                )
            else:
                policy._execute(
                    g, s, t, attempt, table, settings, k=k, bitsource=tape, notes=notes
                )
            self.assertEqual(tape.count, len(tape.words))

        run(graph, root.s, root.t, world.attempt, notes=world.notes)
        self.assertEqual([a.edge for a in world.log], list(ids))
        self.assertEqual(world.position, root.t)
        self.assertEqual(
            world.length, audit(graph, root.s, root.t, world.blocked, world.log)
        )
        self.assertEqual(F(world.length, graph.scale), cost * factor)
        replay(graph, root.s, root.t, world.log, 0, strategy=run)
        return world

    def test_residual_prefix_survives_repricing(self):
        first = ("S", ("P", *([-1] * 8), -2, 25), 10)
        spec = ("P", ("P", first, ("S", 19, -1)), *([10**8] * 18))
        widths = [2, 1, 1] + [20] * 16 + [1, 20, 20, 1, 1, 20, 20, 1]
        words = [(w, {1: 0, 2: 2, 20: M - 1}[w]) for w in widths]
        world = self.walk(spec, words, list(range(9)) + [11, 12, 11, 9, 10], 73)
        self.assertEqual(
            [x[2] for x in events(world, "round")], [F(275, 16), F(171875, 4096)]
        )
        self.assertEqual(len(events(world, "activate")), 1)
        self.assertEqual(len(events(world, "invoke")), 2)
        self.assertEqual([x[5] for x in events(world, "failed")[:8]], list(range(1, 9)))

    def test_tail_discarded_signal_and_return(self):
        first = ("S", ("P", *([-15] * 16), 23, -15), ("P", -1, 9))
        spec = ("P", first, *([10**8] * 11))
        words = [(2, 2), (1, 0), (1, 0)] + [(20, 0)] * 34
        words += [(20, M - 1), (20, 0), (1, 0), (1, 0)]
        world = self.walk(spec, words, list(range(16)) + [17, 16, 18, 16, 16, 19], 78)
        self.assertEqual(events(world, "round")[0][2], 25)
        self.assertEqual(len(events(world, "tail_return")), 1)
        self.assertEqual(events(world, "overflow"), [])

    def test_empty_caps_keep_the_initial_origin_and_dead_children(self):
        spec = ("P", -1, 1 << 120, *([1 << 125] * 29))
        words = [(w, 0) for w in (2, 1, 20, 20, 1)]
        world = self.walk(spec, words, [0, 1], 1 << 120)
        caps = [F(5, 4) ** (4 * j) for j in range(95)]
        self.assertEqual([x[2] for x in events(world, "round")], caps)
        self.assertEqual(len(events(world, "history")), 2)

    def test_all_shifts_and_budget_equality(self):
        spec = ("P", -64, 100, *([1000] * 29))
        for shift in range(4):
            with self.subTest(shift=shift):
                words = [(2, shift), (1, 0), (20, 0), (20, 0)]
                caps = [64 * F(5, 4) ** shift]
                if shift < 2:
                    words.append((1, 0))
                    caps.append(caps[0] * F(625, 256))
                world = self.walk(spec, words, [0, 1], 100)
                self.assertEqual([x[2] for x in events(world, "round")], caps)

    def test_first_option_at_tolerance_and_rational_scaling(self):
        # At T=1250 and q=800, J=1250/4 + 450**2/5000 = 353 exactly.
        for price, reverse, selected in (
            (1153, 0, 0),
            (1154, 0, 1),
            (1153, 1, 1),
            (800, 1, 1),
        ):
            spec = ("P", price, 800, *([5000] * 29))
            for unit in (1, F(1, 3), F(1 << 160, 5)):
                with self.subTest(price=price, reverse=reverse, unit=unit):
                    self.walk(
                        spec,
                        [(2, 2), (1, reverse)],
                        [selected],
                        spec[1 + selected],
                        factor=unit,
                    )

    def test_label_threshold_is_checked_before_a_dead_option(self):
        spec = ("P", 24, -16, 16, *([100] * 28))
        for label_word, chosen in ((M // 2 - 1, 0), (M // 2, 2)):
            words = [(2, 2), (1, 0), (20, label_word), (20, M - 1)]
            self.walk(spec, words, [1, chosen], spec[1 + chosen])

    def test_repeated_marks_zero_gaps_and_activation_before_the_interval(self):
        spec = ("P", 24, ("S", 15, ("P", -1, -1, 1)), *([100] * 27))
        words = [(2, 2), (1, 0), (20, M - 1), (20, 0)]
        for quota, mark, stop in (
            (8, M // 2, False),
            (8, M // 2 - 1, True),
            (2, M - 1, True),
        ):
            with self.subTest(quota=quota, mark=mark):
                cfg = (
                    policy.parameters(31)._replace(quota=quota) if quota == 2 else None
                )
                ids = [1, 2, 1, 1, 3, 1] + ([0] if stop else [1, 4])
                world = self.walk(
                    spec,
                    words + [(20, mark), (20, 0)],
                    ids,
                    84 if stop else 76,
                    settings=cfg,
                )
                self.assertEqual([x[4] for x in events(world, "failed")], [0, 0])
                self.assertEqual(len(events(world, "activate")), int(quota == 2))

    def test_record_uses_the_rounded_probability_even_on_a_mark(self):
        spec = ("P", ("S", 400, ("P", -176, 177)), 576, *([1000] * 27))
        p = F((M + 2) // 3, M)
        for signal_word in (0, M - 1):
            words = [(2, 0), (1, 0), (20, 0), (20, signal_word)]
            world = self.walk(spec, words, [0, 1, 0, 3], 1376)
            self.assertEqual(
                events(world, "history")[-1][2:], (2, 176 + (2 * p - p * p) * 400, 1)
            )

    def test_signal_boundary_with_no_mark(self):
        spec = ("P", *([-576] * 15), ("S", 400, ("P", -176, 177)), 576, *([1000] * 12))
        words = [(2, 0), (1, 0)] + [(20, M - 1)] * 31
        numerator = (M + 2) // 3
        for signal_word, hit in ((numerator - 1, True), (numerator, False)):
            ids = list(range(17)) + ([15, 18] if hit else [17])
            world = self.walk(
                spec, words + [(20, signal_word)], ids, 1376 if hit else 577
            )
            self.assertEqual(events(world, "history")[15][2:], (16, 576, F(1, 2)))

    def test_tail_limit_equality_strict_excess_and_disconnection(self):
        # An earlier failure leaves a cut strictly inside the suffix. The
        # chosen option is now 96, T=100 and the tail limit is 25.
        spine = ("P", *([-60] * 16), 92, -60)
        for suffix, ending, cost in (
            (("P", -4, 29), [19], 121),
            (("P", -4, 30), [16, 16, 19], 306),
            (-4, [16, 19], 384),
        ):
            with self.subTest(suffix=suffix):
                spec = ("P", ("S", spine, suffix), *([200] * 12))
                words = [(2, 2), (1, 0), (1, 0)] + [(20, 0)] * 34
                words += [(20, M - 1), (20, 0)]
                if cost != 121:
                    words += [(1, 0), (1, 0)]
                ids = list(range(16)) + [17, 16, 18] + ending
                world = self.walk(spec, words, ids, cost)
                self.assertEqual(events(world, "overflow"), [])

    def test_ordinary_limit_strict_overflow_and_history_frozen_across_blocks(self):
        # K=100 gives a=64. The first 15 failures force returns. After
        # that each increase costs one and signals with rounded p=64/65.
        # The departure crosses both indices 32 and 64 without restarting.
        for count in (65, 66):
            links = [("P", -1, 2)] * count
            spec = ("P", *([-260] * 15), ("S", 260 - count, *links))
            words = [(2, 0), (1, 0)] + [(27, (1 << 27) - 1)] * (2 * (15 + count))
            ids = list(range(146))
            if count == 66:
                ids += [146] + list(range(145, 14, -2)) + list(range(15, 148, 2))
                words.append((1, 0))
            world = self.walk(spec, words, ids, 325 if count == 65 else 974, k=99)
            self.assertEqual(
                [item[3] for item in events(world, "overflow")],
                [] if count == 65 else [66],
            )
            self.assertEqual(events(world, "history")[15][2:], (16, 260, F(1, 2)))
            self.assertEqual(len(events(world, "history")), 16 + int(count == 66))

    def test_nested_searches_share_history_but_use_fresh_departures(self):
        cfg = policy.parameters(31)._replace(quota=1)
        spec = ("S", ("P", -1, -2, -3, 4), 8)
        words = [(2, 1), (20, 0), (20, 0), (1, 0)] + [(20, 0)] * 4
        world = self.walk(spec, words, range(5), 12, settings=cfg)
        self.assertEqual(
            [x[2:4] for x in events(world, "history")],
            [(1, F(45, 4)), (2, 1), (2, 1), (2, 1), (4, F(5, 2)), (4, F(5, 2))],
        )

    def test_nested_active_prefixes_and_fresh_inner_order_in_later_cap(self):
        cfg = policy.parameters(31)._replace(quota=1)
        spec = ("S", ("P", -4, 4), ("P", -4, 4), ("P", -5, 14, 14))
        words = [(2, 0)] + [(1, 0), (20, 0), (20, 0)] * 3 + [(1, 0), (1, 0), (1, 1)]
        world = self.walk(spec, words, [0, 1, 2, 3, 4, 3, 1, 1, 3, 6], 38, settings=cfg)
        self.assertEqual(len(events(world, "invoke")), 4)
        self.assertEqual(len(events(world, "inner")), 4)
        self.assertEqual([x[2] for x in events(world, "round")], [13, F(8125, 256)])
        self.assertEqual(events(world, "history")[-1][2:], (1, F(8125, 256), 1))

    def test_activation_in_pass_resets_positive_subtotal_without_draws(self):
        cfg = policy.parameters(31)._replace(quota=2)
        a, b = ("P", -4, -4, 4), ("P", -1, 9)
        spec = ("S", 4, a, b, a, b, 1)
        words = [(2, 0)] + [(20, 0)] * 4
        ids = [0, 1, 0, 0, 2, 0, 0] + list(range(3, 12))
        world = self.walk(spec, words, ids, 47, settings=cfg)
        self.assertEqual([x[4] for x in events(world, "activate")], ["regular", "pass"])
        self.assertEqual([x[3] for x in events(world, "invoke")], [0, 9])
        self.assertEqual(events(world, "retire"), [])

    def test_pass_retirement_is_strict_and_never_rewinds_after_arrival(self):
        cfg = policy.parameters(31)._replace(quota=2)
        words = [(2, 0)] + [(20, 0)] * 4
        for price in (1, 2):
            spec = ("S", 4, ("P", -4, -4, 4), ("P", -1, 10), ("P", -1, price), 1)
            ids = [0, 1, 0, 0, 2, 0, 0, 3, 4, 5, 6, 7]
            if price == 2:
                ids += [7, 5, 3, 0, 0, 3, 5, 7]
            world = self.walk(
                spec, words, ids + [8], 36 if price == 1 else 77, settings=cfg
            )
            self.assertEqual(
                [x[3] for x in events(world, "retire")], [] if price == 1 else [12]
            )
