"""Physical traces and exact coin boundaries for the orientation-aware policy."""
from fractions import Fraction as F
import unittest

from ctp.graph import Graph
from ctp.oriented import OrientedTraveller, navigate
from ctp.sim import World, audit, replay, simulate
from tests.test_chain import fixture
from tests.test_ordered import AGAIN, SKIP, STRICT


SHORTCUT = "gt5 xg5* zg2 xu175 uw703 wn40 ns40 sx980 sz990"
FAILED = SHORTCUT.replace("wn40", "wn40*")
GATE = ("sw8335 wt1* wx1610* sx8800 xv100* vt1000 sa7200 av400 "
        "ab50* bv380 bu1460 ux50")
INTACT = ("sw8335 wt1* wx1610* sx8890 sd7480 dg10* dr840* dr2000 so8000 "
          "gr1050 go10 ov10* ou1610 uv1600 vx10 rh10 ht10* ht20")
DAMAGED = ("sw8335 wt1* wx1610* sx8890 so8000 gr850 go10 ov10* ou10* "
           "uv1600* vx10 rh10 ht10* ht1200 su7480")
UNRELATED = "gt5 xg5* zg2 rt5 wr238 wb3* bu260 ux175 sx980 sz990 sw520*"
DIRECTED = ("sa844 at1* aw239 wx50 xy150 ym30 mt5* sx750 sm950 st1100 "
            "sb860 by1* bf200 fm100")
MOVING = "sx8 xt1* xy1 yt2"

RESTART = (18, 37360)
PHASES = (18, 37361)
ON = (18, 223022)
OFF = (18, 223023)
SPLIT_IN = ("split", 599185)
SPLIT_OUT = ("split", 599186)
CONTINUE = (22, 0)
INNER = ("chain", 466033)
NEUTRAL = ("chain", 466034)
OUTER = ("chain", 699051)
VALIDATE = (1, 0)
RETRACE = (1, 1)
C = F(699051, 1 << 20)
EPS = F(1, 1 << 160)


class Tape:
    """Distinguish the two kinds of 20-bit draw even on an empty chain."""

    def __init__(self, draws, notes):
        self.draws = list(draws)
        self.notes = notes

    def getrandbits(self, width):
        if not self.draws:
            raise AssertionError(("unexpected draw", width, self.notes))
        expected, value = self.draws.pop(0)
        if width == 20:
            site = ("order-draw", expected)
            if not self.notes or self.notes[-1] != site:
                raise AssertionError((site, self.notes))
        elif width != expected:
            raise AssertionError((width, expected, self.notes))
        if width == 22 and self.notes[-1][0] != "gap":
            raise AssertionError(("missing gap", self.notes))
        if not 0 <= value < 1 << width:
            raise AssertionError((value, width))
        return value


def edges(world):
    return [a.edge for a in world.log]


def failures(world):
    return [a.edge for a in world.log if not a.open]


class Walk(unittest.TestCase):
    def play(self, spec, draws, cost, *, cap=1000, order="st", arrived=True, known=()):
        """cap=None runs the complete strategy with its initial mixture draw."""
        g, s, t, closed = fixture(spec, order)
        w = World(g, s, t, closed)
        tape = Tape(draws, w.notes)
        if cap is None:
            navigate(g, s, t, w.attempt, bitsource=tape, notes=w.notes)
        else:
            tr = OrientedTraveller(g, s, t, w.attempt, bitsource=tape, notes=w.notes)
            tr.known.update(known)
            self.assertEqual(tr.phase(cap), arrived, w.notes)
            self.assertEqual(tr.known, set(known).union(failures(w)))
            self.assertTrue(set(known).isdisjoint(edges(w)))
            if not arrived:
                self.assertEqual(tr.steps, [])
        self.assertFalse(tape.draws, (tape.draws, w.notes))
        self.assertEqual(w.position, t if arrived else s)
        self.assertEqual(w.length, cost, (w.log, w.notes))
        if arrived:
            self.assertEqual(audit(g, s, t, closed, w.log), cost)
        return w


class Returns(Walk):
    def test_incomplete_shortening_leaves_the_reservation_available(self):
        # The alternative approach through y fails before h. The old
        # reservation at d is still eligible when this prefix attempt ends.
        spec = "sk834 kt5* kd180* dh5 hy5* yt120* ht110 sy735 sd800"
        w = self.play(spec, [ON, CONTINUE, INNER], 4053, order="stkdhy")
        self.assertEqual(edges(w), [0, 1, 2, 0, 7, 4, 5, 7, 8, 3, 6])
        self.assertEqual([n[1] for n in w.notes if n[0] == "entry"], [2, 3, 3])
        self.assertIn(("gate", 3, 4), w.notes)
        self.assertIn(("blocked", "prefix", 4, 5), w.notes)
        self.assertIn(("blocked", "prefix-2", 5, 5), w.notes)
        self.assertNotIn(("only", 3), w.notes)

    def test_same_blocker_can_be_approached_both_ways(self):
        # At the identical world and cap the first two decisions change
        # the upstream endpoint of uv. The true distances are 920 and 935.
        spec = ("sb755 bx5 xa210 xa210 at15* au10* uv20* vc10* ct15* yc210 yc210 wy5 "
                "sw755 sr920 ru30 sz920 zv30 st1001 sp890 pu30 sq925 qv10")
        for switch, cost in ((ON, 7635), (OFF, 7680)):
            rest = [CONTINUE, INNER, SPLIT_IN, SPLIT_IN]
            left = self.play(spec, [switch, SPLIT_IN]+rest, cost, arrived=False)
            right = self.play(spec, [switch, SPLIT_OUT, SPLIT_IN]+rest, cost, arrived=False)
            self.assertEqual(edges(left)[8:11], [13, 14, 6])
            self.assertEqual(edges(right)[8:11], [15, 16, 6])
            self.assertEqual(edges(left)[11:13], [19, 18] if switch == ON else [14, 13])
            self.assertEqual(edges(right)[11:13], [21, 20] if switch == ON else [16, 15])

    def test_skipped_reserve_spent_on_each_type_of_later_return(self):
        base = "sa837 at1* ax220 xy10* yo100 ot70 sx660* yr100 rm100 mt90* sm900 sz990 zt5"
        lost = "sa837 at1* ax170 xy75* yo100 ot80 sx670* yr106 rm100 mt45* sm955 sz990 zt5"
        for spec, cost in ((base, 4869), (base+" xy10", 4869), (lost, 4991)):
            w = self.play(spec, [ON, CONTINUE, OUTER, SPLIT_IN], cost)
            self.assertEqual(failures(w), [1, 9, 3])
            self.assertIn(("shortcut", 951 if spec == lost else 870, (8, 7, 3, 6)), w.notes)
            self.assertIn(("blocked", "reverse", 3), [note[:3] for note in w.notes])


    def test_shortcut_clears_the_walk_stack(self):
        w = self.play(SHORTCUT, [ON, SPLIT_IN], 2935)
        self.assertEqual(edges(w), [7, 1, 3, 4, 5, 6, 8, 2, 0])
        off = self.play(SHORTCUT, [OFF, SPLIT_IN], 2957)
        self.assertEqual(edges(off), [7, 1, 7, 8, 2, 0])
        other = self.play(SHORTCUT, [ON, SPLIT_OUT], 997)
        self.assertEqual(edges(other), [8, 2, 0])

    def test_failed_reverse_validates_only_the_unwalked_prefix(self):
        back = [7, 1, 3, 4, 5, 4, 3, 7]
        finish = [8, 2, 0]
        tails = self.play(FAILED, [ON, SPLIT_IN, RETRACE], 4713)
        heads = self.play(FAILED, [ON, SPLIT_IN, VALIDATE], 4793)
        both = self.play(FAILED.replace("ns40", "ns40*"), [ON, SPLIT_IN, VALIDATE], 4713)
        self.assertEqual(edges(tails), back + finish)
        self.assertEqual(edges(heads), back + [6, 6] + finish)
        self.assertEqual(edges(both), back + [6] + finish)
        self.assertEqual(failures(both), [1, 5, 6])
        self.assertEqual(heads.log[:len(back)], both.log[:len(back)])

    def test_empty_validation_prefix(self):
        w = self.play(SHORTCUT.replace("ns40", "ns40*"), [ON, SPLIT_IN, VALIDATE], 4793)
        self.assertEqual(edges(w), [7, 1, 3, 4, 5, 6, 5, 4, 3, 7, 8, 2, 0])

    def test_shortcut_length_may_equal_the_limit_but_must_beat_the_approach(self):
        # 35/36 of 1008 is 980, the length of the alternate return.
        tied = SHORTCUT.replace("uw703", "uw725")
        longer = tied.replace("sx980", "sx985")
        self.play(tied, [ON, SPLIT_IN], 2957, cap=1008)
        self.play(longer, [ON, SPLIT_IN], 2962, cap=1008)
        self.play(longer, [ON, SPLIT_IN], 2967, cap=1008-EPS)

    def test_validation_is_strict_and_counts_only_the_reverse(self):
        spec = FAILED.replace("uw703 wn40* ns40", "uw505 wn140* ns138")
        cap = 680/C
        self.play(spec, [ON, SPLIT_IN], 4317, cap=cap)
        self.play(spec, [ON, SPLIT_IN, VALIDATE], 4593, cap=cap-EPS)

    def test_reverse_gate_uses_the_reached_mark(self):
        w = self.play(GATE, [ON, CONTINUE, INNER], 28360, cap=10000)
        self.assertEqual(edges(w), [0, 1, 2, 0, 3, 4, 11, 10, 8, 9, 5])
        other = self.play(GATE, [OFF, CONTINUE, INNER], 42870, cap=10000)
        self.assertEqual(edges(other), [0, 1, 2, 0, 3, 4, 3, 6, 7, 5])

    def test_nearer_of_gate_and_target(self):
        spec = GATE.replace("bv380", "bv1300")
        for direct, cost, end in ((1250, 28230, [12]), (1350, 29280, [9, 5])):
            w = self.play(spec + f" bt{direct}", [ON, CONTINUE, INNER], cost, cap=10000)
            self.assertEqual(edges(w), [0, 1, 2, 0, 3, 4, 11, 10, 8] + end)

    def test_local_retry_even_when_failed_gate_search_spends_the_residual(self):
        # From b, reaching t via o costs 1180 and reaching v costs 1300.
        # The failed search crosses oh, so h remains a useful local anchor.
        spec = ("sw8335 wt1* wx1610* sx8800 xv100* vo1000 sa7200 av400 "
                "ab50* bv1300 bu1460 ux50 bo1150 oh10 ht20* ht30")
        w = self.play(spec, [ON, CONTINUE, INNER], 28170, cap=10000)
        self.assertEqual(edges(w), [0, 1, 2, 0, 3, 4, 11, 10, 8, 12, 13, 14, 15])

    def test_unrelated_branch_failure_after_435(self):
        w = self.play(UNRELATED, [ON, SPLIT_IN, SPLIT_IN], 3827)
        self.assertEqual(edges(w), [8, 1, 7, 6, 5, 6, 7, 8, 9, 2, 0])
        self.assertEqual(failures(w), [1, 5])

    def test_skipped_edge_restriction_uses_the_source_direction(self):
        # The first outer chain skips wx, xy, mt. The mt reservation pops.
        # The surviving xy list checks x even though the physical walk leaves y.
        draws = [ON, CONTINUE, OUTER, CONTINUE, OUTER]
        prefix = [0, 1, 0, 10, 11, 10, 8, 6]
        allowed = self.play(DIRECTED, draws, 5288, arrived=False)
        self.assertEqual(edges(allowed), prefix + [5, 4, 7])
        expensive = DIRECTED.replace("sx750", "sx751")
        denied = self.play(expensive, draws, 5308, arrived=False)
        self.assertEqual(edges(denied), prefix + [8])
        # Identical observations alone do not create a skipped proposal.
        fresh = self.play(expensive, [ON], 1881, arrived=False, known={1, 11})
        self.assertEqual(edges(fresh), [8, 6, 5, 4, 7])

    def test_denied_shortest_route_still_allows_a_different_shortcut(self):
        spec = "sa844 at1* aw239 wc100 cx1 xg35 gt5* sx900 sg950 st1100 sy940 yg3"
        w = self.play(spec, [ON, CONTINUE, OUTER], 3581, arrived=False)
        self.assertEqual(edges(w), [0, 1, 0, 8, 6, 11, 10])


class Attachments(Walk):
    def test_intact_birth_block_and_local_retry_on_both_phase_branches(self):
        # The port approach uses 13 and 12 after both have left the support.
        path = [0, 1, 2, 0, 4, 5, 6, 4, 3, 14, 11, 13, 12, 10, 9, 15, 16, 17]
        for switch in (ON, OFF):
            w = self.play(INTACT, [switch, CONTINUE, INNER], 44830, cap=10000)
            self.assertEqual(edges(w), path)
            early = INTACT.replace("ht20", "ht20* ht1100")
            w = self.play(early, [switch, CONTINUE, INNER], 45910, cap=10000)
            self.assertEqual(edges(w), path + [18])

    def test_failure_before_port_retraces_without_a_second_return(self):
        spec = INTACT.replace("ou1610", "ou1610*")
        for switch in (ON, OFF):
            w = self.play(spec, [switch, CONTINUE, INNER], 61720, cap=10000)
            self.assertEqual(edges(w)[8:], [3, 14, 11, 13, 12, 13, 14, 3, 8, 10, 9, 15, 16, 17])

    def test_port_route_ignores_a_physical_chord_outside_the_birth_support(self):
        # The chord costs less than the 3210 trip through u, yet exceeds qL.
        for chord in (" vo2700", " vo2700*"):
            w = self.play(INTACT + chord, [ON, CONTINUE, INNER], 44830, cap=10000)
            self.assertEqual(edges(w)[10:13], [11, 13, 12])
            self.assertNotIn(18, edges(w))

    def test_damaged_birth_block_cannot_trigger_a_priority_trial(self):
        for switch in (ON, OFF):
            w = self.play(DAMAGED, [switch, CONTINUE, INNER], 59500, cap=10000)
            self.assertEqual(failures(w), [1, 2, 8, 9, 7, 12])
            self.assertEqual(edges(w)[8:13], [3, 10, 7, 10, 3])

    def test_priority_requires_strictly_more_than_gamma_times_cap(self):
        spec = INTACT.replace("sx8890", "sx8879")
        cap = F(8889 * 3, 4) / C
        self.play(spec, [OFF, CONTINUE, INNER], 58498, cap=cap)
        self.play(spec, [OFF, CONTINUE, INNER], 44819, cap=cap-EPS)


class Decisions(Walk):
    def test_neutral_walks_the_proposal_without_reserving_it(self):
        for choice in (NEUTRAL, ("chain", 699050)):
            w = self.play(GATE, [ON, CONTINUE, choice], 25270, cap=10000)
            self.assertEqual(edges(w), [0, 1, 2, 0, 6, 7, 5])
        w = self.play(GATE, [ON, CONTINUE, OUTER], 25270, cap=10000)
        self.assertEqual(edges(w), [0, 1, 0, 6, 7, 5])
        hidden = self.play(GATE.replace("wx1610*", "wx1610"), [ON, CONTINUE, OUTER],
                           25270, cap=10000)
        self.assertEqual((hidden.log, hidden.notes), (w.log, w.notes))

    def test_moving_continuation_boundary_and_empty_chain(self):
        for cap in (F(9), F(19, 2)):
            count = ((1 << 22) * (16/cap - 1)) // 1
            for choice in (INNER, NEUTRAL, OUTER):
                outer = choice == OUTER
                w = self.play(MOVING, [(18, 0), (22, count-1), choice],
                              16 if outer else 11, cap=cap, arrived=not outer)
                self.assertIn(("gap", 1 - 8/cap, count), w.notes)
            self.play(MOVING, [OFF, (22, count)], 11, cap=cap)

    def test_repeated_proposals_and_two_forced_trials(self):
        w = self.play(AGAIN, [OFF, CONTINUE, INNER, NEUTRAL, INNER], 5839)
        self.assertEqual(failures(w), [1, 5, 9, 12])
        forced = self.play(AGAIN, [OFF, (22, 4068474)], 4881)
        self.assertEqual(failures(forced), [1, 5, 9])
        stop = self.play(AGAIN, [OFF, (22, 4068473), NEUTRAL, OUTER], 3923)
        self.assertEqual(failures(stop), [1, 5])

    def test_frozen_gate_price_survives_shortening(self):
        w = self.play(SKIP, [OFF, CONTINUE, INNER, (22, 2944401)], 3487)
        self.assertIn(("gap", F(149, 1000), 2944401), w.notes)
        neutral = self.play(SKIP, [OFF, CONTINUE, NEUTRAL, (22, 2936012)], 3487)
        self.assertIn(("gap", F(3, 20), 2936012), neutral.notes)

    def test_prefix_mark_must_be_within_a_quarter_cap(self):
        spec = STRICT.replace("vd199 de200", "vd100 de149").replace("eu145 uj144", "eu130 uj119")
        w = self.play(spec, [OFF, CONTINUE, INNER], 6819, order="syt")
        self.assertEqual(failures(w), [1, 4, 7, 12, 15, 18])
        other = self.play(spec.replace("de149", "de150"), [OFF, CONTINUE, INNER],
                          5823, order="syt")
        self.assertEqual(failures(other), [1, 4, 7, 12])

    def test_latest_eligible_mark_before_nearest_goal(self):
        spec = STRICT.replace("bv240", "bv75").replace("vd199 de200 et1*", "vd100 de149 et1")
        w = self.play(spec + " yt200", [OFF, CONTINUE, INNER], 3831, order="syt")
        self.assertEqual(edges(w)[-4:], [12, 13, 14, 15])
        other = self.play(spec.replace("de149", "de150") + " yt200",
                          [OFF, CONTINUE, INNER], 3951, order="syt")
        self.assertEqual(edges(other)[-4:], [12, 11, 10, 21])

    def test_zero_residual_suppresses_a_second_search(self):
        spec = STRICT.replace("vd199 de200", "vd100 de66").replace("eu145 uj144", "eu130 uj119")
        cap = 501 / (C - F(1, 6))  # b2+b3 = (2*alpha-u)*cap
        self.play(spec, [OFF, CONTINUE, INNER], 6155, order="syt", cap=cap)
        self.play(spec, [OFF, CONTINUE, INNER], 6653, order="syt", cap=cap-EPS)


class Journeys(Walk):
    def test_strategy_threshold_and_shift(self):
        self.play("sa8 at1* sb9 bt1* sc9 ct1", [RESTART], 44, cap=None)
        w = self.play(SHORTCUT, [PHASES, (29, 60694626), ON, SPLIT_IN], 2935, cap=None)
        caps = [n[1] for n in w.notes if n[0] == "phase"]
        self.assertEqual(len(caps), 1)
        self.assertTrue(1000 < caps[0] < F(1000001, 1000))
        self.play(INTACT, [PHASES, (29, 339650534), OFF, CONTINUE, INNER], 44830, cap=None)

    def test_next_phase_keeps_observations_and_draws_a_fresh_return_coin(self):
        draws = [PHASES, (29, 0), ON, CONTINUE, OUTER, OFF]
        w = self.play(MOVING, draws, 27, cap=None)
        self.assertEqual(edges(w), [0, 1, 0, 0, 2, 3])
        self.assertEqual([n[1] for n in w.notes if n[0] == "phase"], [9, 12])
        self.play(MOVING, [OFF], 11, cap=12, known={1})

    def test_empty_scheduled_caps_consume_no_coins(self):
        draws = [PHASES, (29, (1 << 29)-1), OFF, ON]
        w = self.play("sa9 at1* st1000000", draws, 1000018, cap=None)
        first, last = [n[1] for n in w.notes if n[0] == "phase"]
        self.assertTrue(13 < first < F(40, 3))
        self.assertTrue(last*F(3, 4) < 1000000 <= last)

    def test_replay_from_endpoint_outcomes_without_notes(self):
        for spec in (FAILED, GATE, INTACT, DAMAGED, UNRELATED, AGAIN, STRICT, SKIP):
            g, s, t, closed = fixture(spec)
            for seed in range(8):
                with self.subTest(spec=spec, seed=seed):
                    w = simulate(g, s, t, closed, seed, strategy=navigate)
                    replay(g, s, t, w.log, seed, strategy=navigate)
                    self.assertEqual(audit(g, s, t, closed, w.log), w.length)

    def test_exact_rescaling(self):
        g, s, t, closed = fixture(FAILED)
        for scale in (F(1, 37), 2**1200):
            graph = Graph(g.n, [(u, v, w*scale) for u, v, w in g.edges])
            w = World(graph, s, t, closed)
            tape = Tape([ON, SPLIT_IN, VALIDATE], w.notes)
            tr = OrientedTraveller(graph, s, t, w.attempt, bitsource=tape, notes=w.notes)
            self.assertTrue(tr.phase(1000*scale*graph.scale))
            self.assertFalse(tape.draws)
            self.assertEqual(audit(graph, s, t, closed, w.log), 4793*scale*graph.scale)

    def test_empty_walk_disconnection_and_invalid_caps(self):
        g = Graph(3, [(0, 1, 5)])
        world = World(g, 0, 0, {0})
        tape = Tape([], world.notes)
        navigate(g, 0, 0, world.attempt, bitsource=tape)
        self.assertTrue(OrientedTraveller(g, 0, 0, world.attempt, bitsource=tape).phase(7))
        self.assertFalse(world.log)
        for target, closed in ((2, ()), (1, {0})):
            with self.assertRaises(ValueError):
                simulate(g, 0, target, closed, 1, strategy=navigate)
        for cap in (0, -1, 1.5, None, True):
            with self.assertRaises(ValueError):
                OrientedTraveller(g, 0, 1, world.attempt, bitsource=tape).phase(cap)
        self.play("ss1* st5* st5", [RESTART], 5, cap=None)
