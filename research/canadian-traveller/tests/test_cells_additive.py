"""Exact additive scores, bridge observations, and forced pilot decisions."""

from fractions import Fraction as F
from unittest import TestCase

from ctp import cells
from ctp.graph import Graph
from tests.test_cells import ScriptedWalk, events, star


class Additive(ScriptedWalk):
    def test_record_crosses_an_old_disconnection_but_excludes_its_price(self):
        # Order is 1, 3, 4, 6. First 3 loses contact, then 1 and 4.
        # The second record must be the fare at 4. It crosses the old gap
        # at 3, but the old minimum of 100 cannot enter a second record.
        g = Graph(
            5,
            [
                (2, 4, 1),
                (0, 2, 139),
                (2, 3, 1),
                (0, 3, 98),
                (0, 2, 129),
                (1, 2, 1),
                (0, 1, 140),
            ],
        )
        words = [(2, 3), (1, 1)] + [(1, 0)] * 3
        words += [(30, 1), (16, 0), (32, 1), (16, 65535)]
        world = self.walk(g, {2, 5}, words)
        cap = 100 * F(5, 4) ** 3
        self.assertEqual(events(world, "round"), [(cap, (1, 3, 4, 6))])
        self.assertEqual(events(world, "failure"), [(2, True, 98), (5, True, 139)])
        self.assertEqual(
            events(world, "record"), [(1, 100 / cap, F(1, 65536)), (0, 130 / cap, 1)]
        )
        self.assertEqual(
            events(world, "choose")[1], (2, 0, 1, 130 / cap, 140 / cap, 140)
        )

    def test_still_connected_arm_separates_two_newly_disconnected_runs(self):
        # Nonbridge deletions leave {2,4} connected to 3 by edge 2 only.
        # Losing this bridge disconnects both outer arms. The live middle
        # arm separates their runs, so the cheaper right arm cannot own m.
        g = Graph(
            5,
            [
                (1, 2, 1),
                (2, 3, 1),
                (3, 4, 1),
                (4, 1, 1),
                (2, 4, 5),
                (3, 1, 1),
                (0, 2, 109),
                (0, 3, 119),
                (0, 4, 99),
            ],
        )
        words = [(3, 5), (1, 0), (30, 1), (24, 0), (32, 1)]
        world = self.walk(g, {0, 1, 2, 3}, words)
        cap = 100 * F(9, 8) ** 5
        self.assertEqual(events(world, "round"), [(cap, (6, 7, 8))])
        self.assertEqual(
            events(world, "failure"),
            [(0, False, 109), (1, False, 109), (3, False, 114), (2, True, 114)],
        )
        self.assertEqual(events(world, "record"), [(0, 110 / cap, F(1, 1 << 24))])
        self.assertEqual([row[2] for row in events(world, "choose")], [6, 6, 6, 6, 7])

    def test_cubic_scores_and_the_penalty_at_a_disconnected_position(self):
        # After two failures, the raw gap is below 2 epsilon, while the
        # transformed gap lies strictly between 2 epsilon and 4 epsilon.
        g = star([100, 152, 100, 130])
        cap = 100 * F(9, 8) ** 5
        scale = F(257, 256)
        c = 2 * scale**12
        epsilon = 1 / (16 * scale**5)
        gap = 22 / cap
        transformed = gap + ((52 / cap) ** 3 - (30 / cap) ** 3) / (3 * c)
        self.assertTrue(gap < 2 * epsilon < transformed < 4 * epsilon)
        for label, arm, price in ((1 << 23, 3, 130), (1 << 22, 1, 152)):
            words = [(3, 5)] + [(1, 0)] * 5
            words += [(30, 1), (24, 0), (32, 1), (24, label - 1)]
            world = self.walk(g, {5, 7}, words)
            self.assertEqual(
                events(world, "choose")[-1],
                (2, arm, arm, price / cap, price / cap, price),
            )

    def test_block_reset_clears_penalties_and_preserves_the_previous_mean(self):
        g = star([105, 153, 100, 104, 125])
        words = [(3, 5)] + [(1, 0)] * 6
        words += [(30, 1), (24, 0), (32, 1), (24, (1 << 24) - 1), (24, 0), (34, 1)]
        world = self.walk(g, {6, 8, 9}, words)
        cap = 100 * F(9, 8) ** 5
        self.assertEqual(
            events(world, "block"), [(1, 1), (2, 105 / cap), (4, 102 / cap)]
        )
        self.assertEqual([row[2] for row in events(world, "choose")], [0, 2, 3, 4])

    def test_second_trial_in_block_uses_both_squared_terms_in_tolerance(self):
        # The prior block mean and the block's only observation both equal
        # 100/T. The current minimizer costs 130/T even after its penalty.
        cap = 100 * F(9, 8) ** 5
        scale = F(257, 256)
        delta = (30 / cap) ** 2
        b0 = ((2 * scale**12 + delta) / 2 + delta) / (16 * scale**2)
        cutoff = 130 + b0 * cap
        for excess, arm in ((0, 1), (F(1, 1 << 200), 3)):
            g = star([100, cutoff + excess, 100, 130])
            words = [(3, 5)] + [(1, 0)] * 5
            words += [(30, 1), (24, 0), (32, 1), (24, (1 << 24) - 1)]
            world = self.walk(g, {5, 7}, words)
            self.assertEqual(events(world, "choose")[-1][2:4], (arm, 130 / cap))

    def test_exact_local_parameters_at_the_cutoff_in_two_different_blocks(self):
        # At entry X=1 and q=h, so tau = Q * lambda^10 / (16 N).
        # Q=ceil(N^(2/5)) rounds up for 2 and is exact for 32.
        for n, bits, shift, q, scale in (
            (2, 2, 3, 2, F(257, 256)),
            (32, 6, 29, 4, F(261, 256)),
        ):
            cap = 100 * F((1 << bits) + 1, 1 << bits) ** shift
            cutoff = 100 + cap * q * scale**10 / (16 * n)
            for excess, arm in ((0, n - 1), (F(1, 1 << 200), n)):
                with self.subTest(n=n, excess=excess):
                    g = star([100] * (n - 1) + [cutoff + excess, 100])
                    blocked = set(range(n + 2, 2 * n + 1))
                    words = [(bits, shift)] + [(1, 0)] * (n + 2)
                    for trial in range(1, n + 1):
                        if trial & (trial - 1) == 0:
                            width = 30 + 2 * (trial.bit_length() - 1).bit_length()
                            words.append((width, 1))
                        if trial < n:
                            words.append((8 * bits, 0))
                    world = self.walk(g, blocked, words)
                    self.assertEqual(events(world, "choose")[-1][2], arm)
                    self.assertEqual(events(world, "block")[-1], (n, 100 / cap))


class Veto(TestCase):
    def test_strict_threshold_and_position_with_equal_record_prices(self):
        records = [(2, F(1)), (0, F(1)), (1, F(1))]
        # At a=2 exactly two prices count. Their statistic equals 2C.
        self.assertFalse(cells._veto(records, 2, F(2), F(1), F(1)))
        self.assertTrue(cells._veto(records, 3, F(2), F(1), F(1)))
        delta = F(1, 1 << 200)
        self.assertTrue(cells._veto(iter(records), 2, 2 + delta, F(1), F(1)))
        self.assertFalse(cells._veto(records, 2, 2 - delta, F(1), F(1)))
        self.assertFalse(cells._veto(records, 3, F(2), F(1), F(1, 2)))

    def test_inside_count_uses_all_positions_and_includes_the_pilot_ceiling(self):
        z = F(7, 8)
        records = [(i, F(1, 8)) for i in range(4)] + [(i, z) for i in range(5, 9)]
        self.assertFalse(cells._veto(records, 4, z, F(1), F(1)))
        self.assertTrue(cells._veto(records[:-1], 4, z, F(1), F(1)))
        records[-1] = (8, F(1))
        self.assertTrue(cells._veto(records, 4, z, F(1), F(1)))
        self.assertFalse(cells._veto([], 2, 2, 1, 1))


class Pilot(ScriptedWalk):
    def test_dyadic_bins_and_exact_ceiling_on_parallel_arms(self):
        # The first arm costs 7/8 in cap units. The pilot grid has mesh 1/512.
        g = Graph(2, [(0, 1, 21), (0, 1, 16)])
        for ticket, w in (
            (0, F(1, 2)),
            (511, F(1, 2)),
            (512, F(1, 4)),
            (1022, F(1, 1024)),
            (1023, 1),
            (2047, 1),
        ):
            for word, arm in ((0, 1), (447, 1), (448, 0)):
                with self.subTest(ticket=ticket, word=word):
                    words = [(1, 1), (1, 0), (30, 0), (11, ticket), (11, word)]
                    world = self.walk(g, set(), words)
                    self.assertEqual(events(world, "pilot"), [(1, F(word, 512), w)])
                    self.assertEqual(world.log, [(arm, True)])

    def test_active_pilot_keeps_its_old_threshold_and_records_until_replacement(self):
        # First record m=100/T. With z=2 and W=1, (z-m)^2 is above 2C_1
        # but below 2C_2. Keeping the pilot must veto, replacing it must not.
        g = star([100, 150, 100])
        for z, ticket, w, replace, arm in (
            (2, 1023, 1, False, 2),
            (2, 0, F(1, 2), False, 1),
            (F(7, 8), 1023, 1, False, 1),
            (2, 1023, 1, True, 1),
        ):
            with self.subTest(z=z, w=w, replace=replace):
                words = [(2, 3)] + [(1, 0)] * 4
                words += [(30, 0), (11, ticket), (18, int(z * 65536)), (16, 17)]
                installs = [(1, z, w)]
                if replace:
                    words += [(32, 0), (21, (1 << 21) - 1), (18, 2 << 16)]
                    installs.append((2, 2, 1))
                else:
                    words.append((32, 1))
                world = self.walk(g, {4}, words)
                self.assertEqual(events(world, "pilot"), installs)
                self.assertEqual([row[2] for row in events(world, "choose")], [0, arm])

    def test_new_cap_discards_a_pilot_even_when_the_new_coin_misses(self):
        # Only the first price fits at 100. The next cap admits 210 and 150.
        # The prior pilot could raise the cutoff to 7/8 and accept 210.
        g = star([100, 210, 150])
        words = [(2, 0)] + [(1, 0)] * 4
        words += [(30, 0), (11, 1023), (18, 7 << 13), (16, 0)]
        words += [(1, 0)] * 4 + [(30, 1)]
        world = self.walk(g, {4}, words)
        self.assertEqual(events(world, "pilot"), [(1, F(7, 8), 1)])
        self.assertEqual(events(world, "block"), [(1, 1), (1, 1)])
        self.assertEqual([row[2] for row in events(world, "choose")], [0, 2])
