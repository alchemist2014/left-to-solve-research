"""Small hand-computed cases for the independent tree-policy checks."""
from collections import Counter
from fractions import Fraction as F
import unittest

from checks.apex.oracle import Case, Pilot, Plan, Tree, blocks, play, shapes, vetoes


class TreeOracle(unittest.TestCase):
    def test_tree_counts_and_order(self):
        self.assertEqual([len(shapes(n)) for n in range(2, 6)], [1, 2, 5, 12])
        tree = Tree(((), ((), ())))
        self.assertEqual(tree.paths, ((0,), (2, 1), (3, 1)))
        self.assertEqual([tree.order(x) for x in range(4)],
                         [(0, 1, 2), (1, 2, 0), (0, 2, 1), (2, 1, 0)])

    def test_walk_retraces_and_keeps_exclusions_across_buckets(self):
        case = Case(Tree(((), ((), ()))), (4, 1, 3), {1})
        trace = play(case, Plan())
        self.assertEqual(trace.log, [(2, True), (1, False), (2, True), (0, True)])
        self.assertEqual(trace.notes, [('failure', 1, 1, 1)])
        self.assertEqual(trace.cost, F(23, 4))

    def test_marker_boundary_and_mass(self):
        b = F(1, 2**84)
        self.assertTrue(blocks(b, 1, 1, 0, 2))
        self.assertFalse(blocks(b, 1, 1, F(1, 10**70), 2))
        self.assertTrue(blocks(b, F(3, 2), 1, 0, 2))
        self.assertFalse(blocks(b, F(3, 2) + F(1, 10**70), 1, 0, 2))

    def test_all_prior_prices_can_supply_the_only_veto(self):
        # The sole witness belongs to a record after the first affordable leaf.
        records = [(0, 16), (3, 20)]
        self.assertEqual(vetoes(records, 1, 41, F(9, 10), 180), {21})
        # Equality in the numerical test does not block the pilot.
        self.assertFalse(vetoes([(0, 1)], 1, 3, 1, 2))

    def test_finite_pilot_veto_changes_the_walk(self):
        case = Case(Tree(((),) * 4), (1, 1, F(5, 2), 1), {0, 1})
        off = play(case, Plan(pilot=Pilot(ell=0)))
        on = play(case, Plan(pilot=Pilot()))
        self.assertEqual(off.log[-1], (2, True))
        self.assertEqual(on.log[-1], (3, True))
        self.assertEqual(on.draws[:5], [(4, 0), (1, 0), (56, 0), (20, 2**20-1), (8, 248)])

    def test_tier_and_mixture_equalities(self):
        case = Case(Tree(((),) * 10), (F(11, 10), F(21, 20)) + (1,) * 8, {2}, k=10)
        dfs = play(case, Plan(mode='auto', mixture=102))
        tiers = play(case, Plan(mode='auto', mixture=103))
        self.assertEqual(dfs.log, [(0, True)])
        self.assertEqual(tiers.log, [(2, False), (0, True)])
        self.assertEqual(tiers.draws, [(7, 103), (7, 0), (1, 0)])

    def test_noneligible_witness_and_first_crossing(self):
        from checks.apex.verify_walk import forced
        counts = Counter()
        forced(counts, compare=False)
        for key in ('first_before_charge', 'higher_rank', 'large_prefix',
                    'interior_veto', 'veto_only_from_right', 'left_endpoint_ties',
                    'large_prefix_inequalities', 'terminal_marked_right',
                    'marker_in_larger_exclusion'):
            self.assertGreater(counts[key], 0, key)

    def test_safe_endpoint_convention(self):
        from checks.apex.verify_orders import endpoint_example
        self.assertEqual(endpoint_example(), {'before': [1, 1], 'after': [0, 1]})

    def test_recursive_moment_law(self):
        from checks.apex.verify_moment import moments
        chain = (((),),)
        star = ((), ())
        self.assertEqual(moments(chain, 1, 3, 1), {0: F(14, 9)})
        self.assertEqual(moments(chain, 2, 3, 2), {0: F(13, 12)})
        # Each fixed placement of the representative gives the same star moment.
        self.assertEqual(moments(star, 1, 3, 2), {0: F(5, 4), 2: F(5, 4)})
