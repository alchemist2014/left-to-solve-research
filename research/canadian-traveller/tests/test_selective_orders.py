"""Scripted departures, local continuations, and repeated proposal orders."""
from fractions import Fraction as F

from ctp.graph import Graph
from ctp.selective import SelectiveTraveller
from ctp.sim import World, audit
from tests.test_chain import fixture
from tests.test_selective import (EMPTY, EPS, FORCE, INNER, LOOP, OFF, ON, OUTER,
                                  REPEAT, SPLIT_IN, SPLIT_OUT, Tape, Walk, edges, notes)


CHAIN = "sx820 sa750 st990 xt30* xa180 ab10 bt200"


def orders(w):
    return [row[1:5] for row in notes(w, "order")]


def limits(w):
    return [row[1:3] for row in notes(w, "limit")]


class Orders(Walk):
    def test_danger_eliminates_both_the_direct_entry_and_the_child_at_its_gate(self):
        # At x the avoidance length 428 exceeds both danger thresholds in
        # both settings. Entry a instead has a short route of length 220.
        spec = "sx870 sa750 sz880 xt30* xa208 ab10 bt210 zx10"
        for setting in (ON, OFF):
            self.assertEqual(edges(self.play(spec, [setting], 970)), [1, 5, 6])

    def test_two_children_at_one_gate_are_distinct_choices(self):
        spec = "sx900 sy920 xg10* yg10 gt10"
        for setting, count in ((ON, 9217168), (OFF, 9227637)):
            w = self.play(spec, [setting, (24, count-1)], 2740)
            self.assertEqual(edges(w), [0, 2, 0, 1, 3, 4])
            w = self.play(spec, [setting, (24, count)], 940)
            self.assertEqual(edges(w), [1, 3, 4])

    def test_root_cutoff_and_closed_walk_retry(self):
        w = self.play(LOOP, [ON, SPLIT_IN], 1110)
        self.assertEqual(edges(w), [1, 10, 9, 7, 6, 5])
        self.assertEqual(edges(self.play(LOOP, [ON, SPLIT_OUT], 875)), [0, 3])
        self.assertEqual(edges(self.play(LOOP, [OFF], 875)), [0, 3])
        equal = LOOP.replace("sP860", "sP855").replace("sX775", "sX774")
        self.assertEqual(edges(self.play(equal, [ON], 870)), [0, 3])
        w = self.play(equal, [ON, SPLIT_IN], 1109, cap=1000-EPS)
        self.assertEqual(edges(w), [1, 10, 9, 7, 6, 5])

    def test_disabled_split_threshold_and_exhausted_child(self):
        # The parent loop costs 320, above disabled T = 307.6.
        spec = LOOP.replace("sP860", "sP876")
        w = self.play(spec, [OFF, (24, 9227636)], 2681)
        self.assertEqual(edges(w), [1, 10, 9, 10, 1, 0, 3])
        w = self.play(spec, [OFF, (24, 9227637)], 891)
        self.assertEqual(edges(w), [0, 3])

    def test_store_each_intermediate_parent_radius_and_the_same_price(self):
        w = self.play(CHAIN, [ON, INNER], 1210)
        self.assertEqual(edges(w), [0, 3, 4, 5, 6])
        price = F(17, 20)
        self.assertEqual(orders(w), [(1, (5, 6), "inner", price)])
        pushes = [row[2:6] for row in notes(w, "push") if row[1] == "chain"]
        self.assertEqual(pushes, [(6, 0, 261, price), (5, 200, 61, price)])
        self.assertFalse(limits(w))

    def test_short_pair_and_low_price_suppress_the_draw_only_on_the_correct_side(self):
        low = CHAIN.replace("sx820", "sx779")
        self.assertFalse(orders(self.play(low, [ON], 1169, cap=1000+EPS)))
        w = self.play(low, [ON, (32, 1052384927)], 1169)
        self.assertEqual(orders(w), [(1, (5, 6), "force", F(809, 1000))])
        pair = CHAIN.replace("xa180", "xa151")
        self.assertFalse(orders(self.play(pair, [ON], 1181)))
        self.assertEqual(orders(self.play(pair, [ON, INNER], 1181, cap=1000-EPS))[0][2],
                         "inner")

    def test_three_bins_and_no_limit_on_force_or_disabled_outer(self):
        # Make t the unique cheapest surviving direct entry after the first outer.
        spec = REPEAT.replace("st990", "st870")
        for setting, inner, take in ((ON, 1271243830, 3126203904),
                                     (OFF, 1149829171, 3303587584)):
            for draw, outcome in ((inner-1, "inner"), (inner, "force"),
                                  (take-1, "force"), (take, "outer")):
                with self.subTest(setting=setting, draw=draw):
                    first_outer = outcome == "outer"
                    draws = [setting, (32, draw)] + ([] if first_outer else [FORCE])
                    w = self.play(spec, draws, 2510 if first_outer else 1290)
                    self.assertEqual(orders(w)[0], (1, (6,), outcome, F(17, 20)))
                    if first_outer:
                        self.assertEqual(edges(w), [0, 4, 0, 3])
                        self.assertEqual(len(orders(w)), 1)
                    else:
                        self.assertEqual(edges(w), [0, 4, 5, 6, 7, 8, 9])
                        self.assertEqual(orders(w)[1], (2, (9,), "force", F(17, 20)))
                    expected = [(5, 562), (6, 382)] if first_outer and setting == ON else []
                    self.assertCountEqual(limits(w), expected)

    def test_inner_frame_expires_before_repeat_and_uses_the_original_price(self):
        for first, outcome in ((INNER, "inner"), (FORCE, "force")):
            w = self.play(REPEAT, [ON, first, OUTER], 3010)
            self.assertEqual(edges(w), [0, 4, 5, 6, 7, 6, 5, 0, 3])
            self.assertEqual(orders(w), [(1, (6,), outcome, F(17, 20)),
                                         (2, (9,), "outer", F(17, 20))])
            self.assertCountEqual(limits(w), [(8, 694), (9, 654)])

    def test_order_with_no_bridge_still_commits_a_radius_loss(self):
        spec = EMPTY.replace("st990", "st870")
        w = self.play(spec, [ON, OUTER], 2510)
        self.assertEqual(edges(w), [0, 3, 0, 2])
        self.assertEqual(orders(w), [(1, (), "outer", F(17, 20))])
        self.assertEqual(limits(w), [(4, 552)])
        for first, outcome in ((INNER, "inner"), (FORCE, "force")):
            w = self.play(spec, [ON, first, OUTER], 2870)
            self.assertEqual(edges(w), [0, 3, 4, 5, 4, 0, 2])
            self.assertEqual(orders(w), [(1, (), outcome, F(17, 20)),
                                         (2, (6, 7), "outer", F(17, 20))])
            self.assertCountEqual(limits(w), [(6, 694), (7, 674)])

    def test_repeat_clips_to_the_surviving_interior_of_an_inner_frame(self):
        spec = "sx820 sa750 st990 xt30* xa170 ab10* ab20 bc20 ct190"
        for move, splits in ((INNER, (6,)), (FORCE, (6, 7, 8))):
            w = self.play(spec, [ON, move, INNER], 1220)
            self.assertEqual([row[1] for row in orders(w)], [(7, 8), splits])
            latest = notes(w, "push")[-1]
            self.assertEqual(latest[1:], ("chain", 6, 210, 51, F(17, 20)))
        w = self.play(spec, [ON, INNER, OUTER], 2960)
        self.assertEqual(limits(w), [(6, 694)])

    def test_unsupported_and_bridge_failures_on_proposals_end_the_trip(self):
        for block, expected, cost in (("xa180", [0, 3, 4, 0, 2], 2510),
                                      ("ab10", [0, 3, 4, 5, 4, 0, 2], 2870)):
            spec = CHAIN.replace(block, block+"*").replace("st990", "st870")
            w = self.play(spec, [ON, FORCE], cost)
            self.assertEqual(edges(w), expected)
            self.assertEqual(len(orders(w)), 1)
            self.assertFalse(limits(w))

    def test_forced_proposals_still_track_new_gates_and_retry(self):
        # L = 390, so R = 261 drops xa. The fresh bridge ab anchors at b.
        spec = REPEAT.replace("ct240", "ct210")
        for outcome in (FORCE, INNER):
            w = self.play(spec, [ON, outcome], 1260)
            self.assertEqual(edges(w), [0, 4, 5, 6, 7, 8, 9])
            self.assertEqual(len(orders(w)), 1)

    def test_exact_unit_rescaling_preserves_both_decisions(self):
        g, s, t, closed = fixture(REPEAT)
        for factor in (F(1, 37), 2**1200):
            graph = Graph(g.n, [(u, v, w*factor) for u, v, w in g.edges])
            w = World(graph, s, t, closed)
            tape = Tape([ON, INNER, OUTER], w.notes)
            tr = SelectiveTraveller(graph, s, t, w.attempt, bitsource=tape, notes=w.notes)
            unit = graph.scale*factor
            self.assertTrue(tr.phase(1000*unit))
            self.assertFalse(tape.draws)
            self.assertEqual(audit(graph, s, t, closed, w.log), 3010*unit)
            self.assertEqual(edges(w), [0, 4, 5, 6, 7, 6, 5, 0, 3])
            self.assertCountEqual(limits(w), [(8, 694*unit), (9, 654*unit)])
