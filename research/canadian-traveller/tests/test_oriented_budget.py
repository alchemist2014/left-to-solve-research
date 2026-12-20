"""Public-budget mixture. The cap branch still uses no remaining-count test."""
import unittest

from ctp.oriented import navigate_budgeted
from ctp.sim import World, audit, replay, simulate
from tests.test_chain import fixture
from tests.test_oriented import FAILED, MOVING, SHORTCUT, SPLIT_IN, CONTINUE, OUTER, Tape


class Public(unittest.TestCase):
    def play(self, spec, k, draws):
        g, s, t, closed = fixture(spec, "st")
        world = World(g, s, t, closed)
        bits = Tape(draws, world.notes)
        navigate_budgeted(g, s, t, world.attempt, k=k, bitsource=bits, notes=world.notes)
        self.assertFalse(bits.draws)
        self.assertEqual(audit(g, s, t, closed, world.log), world.length)
        return world

    def test_caps_and_enable_threshold(self):
        start = [(18, 56259), (29, 60694626)]
        self.assertEqual(self.play(SHORTCUT, 1, start + [(18, 183500), SPLIT_IN]).length, 2935)
        self.assertEqual(self.play(SHORTCUT, 2, start + [(18, 183501), SPLIT_IN]).length, 2957)
        w = self.play(MOVING, 1, [(18, 56259), (29, 0), (18, 0), CONTINUE, OUTER, (18, 0)])
        self.assertEqual(w.length, 27)
        self.assertFalse([n for n in w.notes if n[0] == "last"])

    def test_restart_switch_and_mapped_ids(self):
        spec = "sa8 at1* sb9 bt1* sc9 ct1"
        for last in (0, 1):
            w = self.play(spec, 2, [(18, 56258), (1, last)])
            self.assertIn(("last", (0, 2, 3, 4, 5), 1, (1, 1)), w.notes)
            self.assertEqual(w.length, 44 if last == 0 else 26)
        no_switch = self.play(spec, 100, [(18, 56258)])
        self.assertEqual(no_switch.length, 44)
        self.assertFalse([n for n in no_switch.notes if n[0] == "last"])

    def test_empty_no_budget_and_parameter_checks(self):
        self.assertEqual(self.play("st5 st6", 0, []).length, 5)
        g, s, t, _ = fixture("st7", "st")
        world = World(g, s, s, ())
        navigate_budgeted(g, s, s, world.attempt, k=1, bitsource=Tape([], world.notes))
        for value in (-1, None, 0.25, True):
            with self.assertRaises(ValueError):
                navigate_budgeted(g, s, t, world.attempt, k=value)
        self.assertFalse(world.log)

    def test_surplus_and_exact_budgets(self):
        for spec in (SHORTCUT, FAILED, MOVING):
            g, s, t, closed = fixture(spec, "st")
            for k in (len(closed), len(closed)+1):
                for seed in range(25):
                    w = simulate(g, s, t, closed, seed, k=k, strategy=navigate_budgeted)
                    replay(g, s, t, w.log, seed, k=k, strategy=navigate_budgeted)
                    self.assertEqual(audit(g, s, t, closed, w.log), w.length)
