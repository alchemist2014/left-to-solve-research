"""Selective search direction, reverse trials and surviving ordinary choices."""
from fractions import Fraction as F
import unittest

from ctp.selective import shortcut
from tests.test_chain import fixture
from tests.test_selective import (EPS, INNER, N, OFF, ON, SPLIT_IN, SPLIT_OUT, Walk,
                                  edges, notes)


SHORTCUT = "gt5 xg5* zg2 xu175 uw703 wn40 ns40 sx980 sz990"
FAILED = SHORTCUT.replace("wn40", "wn40*")
RETURN = [ON, SPLIT_IN, SPLIT_OUT]
VALIDATE = (1, 0)
RETRACE = (1, 1)
ORDINARY = "sa660 ad10* at220 dt220 xt80 dx210 sx900"
FURTHER = ("sa734 ad2* dt138 au119 uv213 vt28* vt29 su750 "
           "xt80 dx182 sx919")
CHAIN = "sx820 sa750 sc635 st990 xt30* xa180* ab10 bt200 bc40* ct240"
NESTED = ("sx1640 sa1500 sc1270 st1980 xt60* xa360* ab20 bo31 "
          "bc80* co112 ot369")


class ReturnSearch(unittest.TestCase):
    def route(self, limit, *, spec="ya181 aw1 ws740 ys970", known=(), walked=1000, cap=1000):
        g, s, _, _ = fixture(spec, "stya")
        path = shortcut(g, 2, s, set(known), {1: limit}, walked, cap)
        return None if path is None else list(path)

    def test_departure_limit_uses_the_next_vertex_source_price(self):
        self.assertEqual(self.route(180), [3])
        self.assertEqual(self.route(181-EPS), [3])
        self.assertEqual(self.route(181), [0, 1, 2])
        self.assertEqual(self.route(180, spec="ya181 aw1 ws739 ys970"), [0, 1, 2])
        self.assertEqual(self.route(180, spec="ya181 aw1 ws739 ys970", cap=1000-EPS), [3])

    def test_recompute_source_labels_and_keep_parallel_edges_independent(self):
        spec = "ya181 aw1 ws739* ys970 ws740"
        self.assertEqual(self.route(180, spec=spec, known={2}), [3])
        self.assertEqual(self.route(181, spec=spec, known={2}), [0, 1, 4])
        self.assertEqual(self.route(180, spec=spec+" aw2", known={2}), [0, 5, 4])
        self.assertIsNone(self.route(180, spec=spec, known={2, 3}))

    def test_must_strictly_beat_the_approach_but_may_equal_the_cap_fraction(self):
        self.assertIsNone(self.route(181, walked=922))
        self.assertIsNone(self.route(180, walked=970))
        self.assertEqual(self.route(180, walked=971), [3])
        self.assertEqual(self.route(180, spec="ya181 aw1 ws740 ys980"), [3])
        self.assertIsNone(self.route(180, spec="ya181 aw1 ws740 ys980", cap=1000-EPS))


class Returns(Walk):
    def test_success_clears_the_stack_and_disable_retraces_the_original_walk(self):
        w = self.play(SHORTCUT, RETURN, 2935)
        self.assertEqual(edges(w), [7, 1, 3, 4, 5, 6, 8, 2, 0])
        w = self.play(SHORTCUT, [OFF, (24, 0), (24, N-1)], 2957)
        self.assertEqual(edges(w), [7, 1, 7, 8, 2, 0])
        w = self.play(SHORTCUT, [ON, SPLIT_OUT], 997)
        self.assertEqual(edges(w), [8, 2, 0])

    def test_validation_covers_only_the_unwalked_segment_even_on_a_new_failure(self):
        before = [7, 1, 3, 4, 5, 4, 3, 7]
        after = [8, 2, 0]
        self.assertEqual(edges(self.play(FAILED, RETURN+[RETRACE], 4713)), before + after)
        self.assertEqual(edges(self.play(FAILED, RETURN+[VALIDATE], 4793)),
                         before + [6, 6] + after)
        both = FAILED.replace("ns40", "ns40*")
        self.assertEqual(edges(self.play(both, RETURN+[VALIDATE], 4713)), before + [6] + after)
        empty = SHORTCUT.replace("ns40", "ns40*")
        self.assertEqual(edges(self.play(empty, RETURN+[VALIDATE], 4793)),
                         [7, 1, 3, 4, 5, 6, 5, 4, 3, 7] + after)

    def test_validation_threshold_is_strict_and_counts_only_reverse_steps(self):
        spec = FAILED.replace("uw703 wn40* ns40", "uw490 wn140* ns138")
        cap = F(665*10000, 6655)
        self.play(spec, RETURN, 4287, cap=cap)
        self.play(spec, RETURN+[VALIDATE], 4563, cap=cap-EPS)

    def test_Z_equality_and_no_return_tied_with_the_walked_approach(self):
        tied = SHORTCUT.replace("uw703", "uw725")
        longer = tied.replace("sx980", "sx985")
        self.play(tied, RETURN, 2957)
        self.play(longer, RETURN, 2962)
        self.play(longer, RETURN, 2967, cap=1000-EPS)


class OrdinaryResponses(Walk):
    def test_prefix_change_requires_a_still_viable_reservation(self):
        w = self.play(ORDINARY, [ON, SPLIT_IN], 880)
        self.assertEqual(edges(w), [0, 1, 2])
        # After losing ad the x reservation expires and at is now a bridge.
        # Both a and t are eligible at price 880. With children first there
        # is one more ordinary order, and both outcomes take the same walk.
        for second in (SPLIT_IN, SPLIT_OUT):
            w = self.play(ORDINARY.replace(" sx900", ""), [ON, SPLIT_IN, second], 2200)
            self.assertEqual(edges(w), [0, 1, 0, 0, 2])
            self.assertFalse(notes(w, "response"))
            self.assertEqual([n[1] for n in notes(w, "split")], [4, 2])

    def test_a_later_prefix_change_can_take_the_unsettled_response(self):
        spec = "sa660 ad10* ad11* at220* at225 dt220 xt80 dx210 sx900"
        w = self.play(spec, [ON, SPLIT_IN], 2205)
        self.assertEqual(edges(w), [0, 1, 3, 0, 0, 2, 4])

    def test_designated_target_can_be_the_current_vertex(self):
        # a-t is compulsory on every short g-to-t route. The failed a-g
        # prefix leaves us at a, with a second parallel approach to g.
        spec = "sa660 ag5* ag6 at220 au40 ut245 su750 xg10"
        w = self.play(spec, [ON, SPLIT_IN], 880)
        self.assertEqual(edges(w), [0, 1, 3])

    def test_further_test_after_long_failed_approach_and_exact_sigma_threshold(self):
        # From a the new shortest target route reaches v after 332 and fails.
        w = self.play(FURTHER, [ON, SPLIT_IN, (24, 6710886)], 1095)
        self.assertEqual(edges(w), [0, 1, 3, 4, 5, 6])
        w = self.play(FURTHER, [ON, SPLIT_IN, (24, 6710887)], 3131)
        self.assertEqual(edges(w), [0, 1, 3, 4, 5, 4, 3, 0, 10, 8])
        equal = FURTHER.replace("uv213", "uv212")
        self.play(equal, [ON, SPLIT_IN], 3129)
        self.play(equal, [ON, SPLIT_IN, (24, 0)], 1094, cap=1000-EPS)


class ChainResponses(Walk):
    def test_shortening_fails_before_the_gate_on_both_settings(self):
        # Inner reserves ab before xa fails. From s the affordable route to b
        # fails on cb, but a remains eligible through sa and the open bt.
        for setting, count in ((ON, 10838081), (OFF, 10536091)):
            w = self.play(CHAIN, [setting, INNER, (24, count-1)], 2515)
            self.assertEqual(edges(w), [0, 4, 5, 0, 2, 8, 9])
            w = self.play(CHAIN, [setting, INNER, (24, count)], 3870)
            self.assertEqual(edges(w), [0, 4, 5, 0, 2, 8, 2, 1, 6, 7])

    def test_chain_exterior_equal_to_W_minus_c_is_inclusive(self):
        # At cap 2000 the first stored price is 1700/2000. In the second
        # attachment the port is o and its actual exterior is ot = 369.
        w = self.play(NESTED, [ON, INNER, (24, 0)], 5031, cap=2000)
        self.assertEqual(edges(w), [0, 4, 5, 0, 2, 8, 9, 10])
        pushes = [n[2:6] for n in notes(w, "push") if n[1] == "chain"]
        price = F(17, 20)
        self.assertEqual(pushes, [(10, 0, 522, price), (6, 369, 153, price)])
        # The same absolute exterior now strictly exceeds 1700 - c * cap.
        w = self.play(NESTED, [ON, INNER], 7571, cap=2000+EPS)
        self.assertEqual(edges(w), [0, 4, 5, 0, 2, 8, 2, 2, 9, 10])

    def test_an_expensive_primary_in_an_altered_chain_does_not_draw_again(self):
        # After the rejected response at cb, the route b-r-t remains in
        # the frozen attachment but costs 300, too long for a local retry.
        spec = CHAIN.replace("bt200", "bt200*").replace("sc635", "sc630")
        w = self.play(spec + " br60 rt240 sr740", [ON, INNER, (24, 10838081)], 5290)
        self.assertEqual(edges(w), [0, 4, 5, 0, 2, 8, 2, 1, 6, 7, 6, 1, 2, 9])
        self.assertEqual(len(notes(w, "order")), 1)
