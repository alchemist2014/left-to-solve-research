"""Public journeys and fixed-width draw checks for selective returns."""
from fractions import Fraction as F
import unittest

from ctp.graph import Graph, shortest
from ctp.select_rules import WEIGHTS
from ctp.selective import SelectiveTraveller, navigate, navigate_budgeted
from ctp.sim import World, audit, replay, simulate
from tests.test_chain import fixture


N = 1 << 24
EPS = F(1, 2**150)
ON = (24, 13576437)
OFF = (24, 13576438)
SPLIT_IN = (24, 9217167)
SPLIT_OUT = (24, 9217168)
INNER = (32, 0)
FORCE = (32, 1 << 31)
OUTER = (32, (1 << 32)-1)
PHASES = (24, 1971728)
PUBLIC_PHASES = (24, 1890998)
OBSERVED = 1890998 + 14341212
RATIO = F(1000, 739)
REPEAT = "sx820 sa750 sc750 st990 xt30* xa180 ab10 bt200* bc40 ct240"
EMPTY = "sx820 sa750 st990 xt30* xa180 at200* ab20 bt220"
LOOP = "sP860 sX775 st1050 Pt15 Pg5 gt10 go5 ou200 ov70 uv20* Xu120"


class Tape:
    """Consume exactly the scripted draws, with no unplanned randomness."""

    def __init__(self, draws, notes):
        self.draws = list(draws)
        self.notes = notes

    def getrandbits(self, width):
        if not self.draws:
            raise AssertionError(("unexpected draw", width, self.notes))
        expected, value = self.draws.pop(0)
        if width != expected or not 0 <= value < 1 << width:
            raise AssertionError(("unexpected width or draw", width, expected, value, self.notes))
        return value


def edges(world):
    return [a.edge for a in world.log]


def notes(world, event):
    return [row for row in world.notes if row[0] == event]


class Walk(unittest.TestCase):
    def play(self, spec, draws, cost, *, cap=1000, k=None, arrived=True, order="st", known=()):
        """Use cap=None for complete walks. All other caps run a single phase."""
        g, s, t, closed = fixture(spec, order)
        w = World(g, s, t, closed)
        tape = Tape(draws, w.notes)
        if cap is None:
            if k is None:
                navigate(g, s, t, w.attempt, bitsource=tape, notes=w.notes)
            else:
                navigate_budgeted(g, s, t, w.attempt, k=k, bitsource=tape, notes=w.notes)
        else:
            tr = SelectiveTraveller(g, s, t, w.attempt, bitsource=tape, notes=w.notes)
            tr.known.update(known)
            self.assertIs(tr.phase(cap), arrived, w.notes)
            failed = [a.edge for a in w.log if not a.open]
            self.assertEqual(len(failed), len(set(failed)))
            self.assertTrue(set(known).isdisjoint(edges(w)))
            self.assertEqual(tr.known, set(known).union(failed))
            if not arrived:
                self.assertEqual(tr.steps, [])
                self.assertEqual(tr.pos, s)
                remaining = shortest(g, s, tr.known)
                self.assertTrue(t not in remaining.dist or remaining.dist[t] > cap)
            self.assertLessEqual(w.length, cap*(2*len(failed) + int(arrived)))
        self.assertFalse(tape.draws, (tape.draws, w.notes))
        self.assertEqual(w.position, t if arrived else s)
        self.assertEqual(w.length, cost, (w.log, w.notes))
        if arrived:
            self.assertEqual(audit(g, s, t, closed, w.log), cost)
        return w


class PublicJourneys(Walk):
    def test_mixture_and_setting_cutoffs_and_pure_restart(self):
        branches = "sa8 at1* sb9 bt1* sc9 ct1"
        self.play(branches, [(24, PHASES[1]-1)], 44, cap=None)
        self.play(branches, [(24, PUBLIC_PHASES[1]-1)], 44, cap=None, k=2)
        self.play("st1* st2", [], 2, cap=None, k=1)
        self.play("st1 st2", [], 1, cap=None, k=0)
        self.play("st5", [], 5, cap=None, k=10**30)
        for k, start, cutoff in (
            (None, PHASES, 13576438),
            (2, PUBLIC_PHASES, 13892500),
            (2, (24, OBSERVED-1), 13892500),
        ):
            for enabled in (True, False):
                draws = [start, (29, 0), (24, cutoff-int(enabled))]
                w = self.play("st50 st51", draws, 50, cap=None, k=k)
                self.assertEqual(notes(w, "returns"), [("returns", enabled)])
                self.assertEqual(notes(w, "phase"), [("phase", 50)])

    def test_fresh_setting_only_for_an_executed_phase(self):
        w = self.play("sa800 at1* st950", [PHASES, (29, 0), ON, OFF], 2550, cap=None)
        self.assertEqual(edges(w), [0, 1, 0, 2])
        self.assertEqual(notes(w, "phase"), [("phase", 801), ("phase", 801*RATIO)])
        self.assertEqual(notes(w, "returns"), [("returns", True), ("returns", False)])
        draws = [PHASES, (29, (1 << 29)-1), OFF, ON]
        w = self.play("sa800 at1* st1000000", draws, 1001600, cap=None)
        first, last = [row[1] for row in notes(w, "phase")]
        self.assertTrue(1083 < first < 801*RATIO)
        self.assertTrue(last/RATIO < 1000000 <= last)
        while first < 1000000:
            first *= RATIO
        self.assertEqual(last, first)

    def test_every_observed_price_option_at_both_ends_of_its_interval(self):
        start = OBSERVED
        for i, mass in enumerate(WEIGHTS):
            for draw in (start, start+mass-1):
                with self.subTest(i=i, draw=draw):
                    w = self.play("sa900 at1* st950", [(24, draw), (32, 0)],
                                  2750, cap=None, k=2)
                    self.assertEqual(edges(w), [0, 1, 0, 2])
                    cap = F(900*10000, 7393+15*i)
                    self.assertEqual(notes(w, "phase"), [("phase", cap)])
                    self.assertEqual(notes(w, "returns"), [("returns", False)])
            start += mass
        self.assertEqual(start, N)

    def test_observed_position_uses_last_forward_price_and_a_truncated_count(self):
        spec = "sa750 at1* sb770 bt1* sc780 ct1* st800"
        m = 1 << 34
        for index, price, cost in ((0, 750, 2300), (1, 770, 3840), (2, 780, 5400)):
            for draw in ((index*m+2)//3, ((index+1)*m+2)//3-1):
                w = self.play(spec, [(24, OBSERVED), (34, draw)], cost, k=4, cap=None)
                self.assertEqual(notes(w, "phase"), [("phase", F(price*10000, 7393))])
        # k truncates to seven physical edges. The sixth failure never occurs.
        w = self.play(spec, [(24, OBSERVED), (35, (1 << 35)-1)], 5400, k=10**30, cap=None)
        self.assertFalse(notes(w, "phase"))

    def test_observed_zero_keeps_restart_and_empty_caps_use_no_further_draw(self):
        draws = [(24, OBSERVED), (32, 0)]
        w = self.play("st1* sa8 at1* st10", draws, 26, cap=None, k=2)
        self.assertFalse(notes(w, "phase"))
        w = self.play("sa750 at1* sb1500 bt5* st4000", draws, 8500, cap=None, k=2)
        first = F(750*10000, 7393)
        self.assertEqual(notes(w, "phase"), [("phase", first*RATIO**2),
                                             ("phase", first*RATIO**5)])
        self.assertEqual(notes(w, "returns"), [("returns", False)]*2)

    def test_empty_journey_bad_inputs_and_disconnection(self):
        g = Graph(3, [(0, 1, 1)])
        world = World(g, 0, 0, set())
        tape = Tape([], world.notes)
        navigate(g, 0, 0, world.attempt, bitsource=tape)
        navigate_budgeted(g, 0, 0, world.attempt, k=3, bitsource=tape)
        self.assertTrue(SelectiveTraveller(g, 0, 0, world.attempt, bitsource=tape).phase(1))
        for k in (-1, None, True, 1.0, F(1), "1"):
            with self.assertRaises(ValueError):
                navigate_budgeted(g, 0, 1, world.attempt, k=k, bitsource=tape)
        for cap in (-1, 0, True, 1.0, None, "1"):
            with self.assertRaises(ValueError):
                SelectiveTraveller(g, 0, 1, world.attempt, bitsource=tape).phase(cap)
        self.assertFalse(world.log)
        for strategy, options in ((navigate, {}), (navigate_budgeted, {"k": 1})):
            for target, closed in ((1, {0}), (2, set())):
                with self.assertRaises(ValueError):
                    simulate(g, 0, target, closed, 1, strategy=strategy, **options)

    def test_single_phase_keeps_known_ids_and_obeys_exact_cap(self):
        spec = "ss1* st990* st1000 tt1*"
        w = self.play(spec, [ON], 1000, known={1})
        self.assertEqual(edges(w), [2])
        w = self.play(spec, [OFF], 0, cap=1000-EPS, arrived=False)
        self.assertEqual(edges(w), [1])

    def test_radius_with_distant_vertices_and_very_large_costs(self):
        for unit in (1, 2**1200):
            edges = [(0,1,740),(1,2,260),(2,3,200),(2,4,200),(3,4,20)]
            graph = Graph(5, [(u,v,w*unit) for u,v,w in edges])
            world = World(graph,0,2,set())
            tape = Tape([PHASES,(29,0),ON], world.notes)
            navigate(graph,0,2,world.attempt,bitsource=tape,notes=world.notes)
            self.assertEqual([a.edge for a in world.log],[0,1])
            self.assertEqual(world.length,1000*unit)
            self.assertEqual(tape.draws,[])

    def test_seeded_replay_uses_only_the_edge_outcome_tape(self):
        for spec in (REPEAT, EMPTY, LOOP, "ss1* st4* st4 tt1*"):
            g, s, t, closed = fixture(spec)
            for strategy, options in ((navigate, {}), (navigate_budgeted, {"k": 3})):
                for seed in range(10):
                    with self.subTest(spec=spec, strategy=strategy, seed=seed):
                        w = simulate(g, s, t, closed, seed, strategy=strategy, **options)
                        replay(g, s, t, w.log, seed, strategy=strategy, **options)
                        self.assertEqual(audit(g, s, t, closed, w.log), w.length)
