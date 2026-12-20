"""Distance certificates and decisions observed through the public travel API."""
from fractions import Fraction as F
import unittest
from unittest.mock import patch

from ctp.capped import Labels, travel
from ctp.certified import Plan
from ctp.directed_world import Trip
from tests.test_guarantee import RETURN, TRAP, world


class DistanceLabels(unittest.TestCase):
    def test_mandatory_vertex_and_unreachable_spur(self):
        net = world([(0,2,1),(0,3,5),(2,3,1),(3,1,1),(0,4,1)])
        labels = Labels(Plan(net,1,()),0,{0,1,4})
        self.assertEqual(labels.delta,{0:0,1:0,3:0})
        self.assertFalse(labels.fits(4,None))
        self.assertTrue(labels.fits(3,1))
        self.assertFalse(labels.fits(3,0))

    def test_multipliers_preserve_old_scores_and_do_not_charge_returns(self):
        plan = Plan(RETURN,1,())
        for scale,name in ((1,"plain"),(3,"scale3"),(8,"scale8"),(16,"scale16")):
            self.assertEqual(plan.multiplied(scale),plan.scored(name))
        # The return-capable first link costs 4 at every scale.
        self.assertEqual(plan.multiplied(2)[1],[10,0,6])
        for scale in (None,False,0,-1,2.0):
            with self.subTest(scale=scale), self.assertRaises(ValueError):
                plan.multiplied(scale)

    def test_parallel_links_and_incremental_improvements(self):
        net = world([(0,1,4),(0,2,1),(2,3,4),(2,3,1),
                     (3,1,3),(3,4,1),(4,1,1)])
        plan = Plan(net,1,())
        opened = {0,1,2,4}
        labels = Labels(plan,0,opened)
        self.assertEqual(labels.delta,{0:0,1:0,2:4,3:1})
        opened.update((5,6))
        labels.refresh({1,3,4})
        self.assertEqual(labels.delta,{0:0,1:0,2:3,3:0,4:0})
        opened.add(3)
        labels.refresh({2,3})
        self.assertEqual(labels.delta,{x:0 for x in range(5)})
        self.assertEqual(labels.delta,Labels(plan,0,opened).delta)


class CappedTravel(unittest.TestCase):
    def trip(self,net,failed=(),**kwargs):
        w = Trip(net,0,failed)
        self.stats = {}
        cost = travel(net,0,1,w.local,w.step,w.check,stats=self.stats,**kwargs)
        self.assertIs(type(cost),int)
        self.assertEqual((cost,w.pos),(w.cost,1))
        return cost,w.steps,w.checks

    def test_exact_round_trip_threshold_in_scaled_units(self):
        # h(0)=7, return to 0 costs 8 in addition to the optimistic distance.
        bound = F(15,7)
        for cap in (bound,None):
            self.assertEqual(self.trip(RETURN,[2],cap=cap),(18,[0,0,1],[]))
        self.assertEqual(self.trip(RETURN,[2],cap=bound-F(1,10**30)),
                         (10,[1],[(0,2)]))

    def test_largest_scale_that_meets_both_physical_limits(self):
        net = world([(0,1,20),(0,2,10,"both"),(2,1,13),(0,1,40,"both")])
        for cap,soft,scale,cost in ((2,F(23,20),2,23),(1,2,1,20),
                                     (2,2,16,40),(None,1,1,20)):
            with self.subTest(cap=cap,soft=soft):
                self.assertEqual(self.trip(net,cap=cap,soft=soft)[0],cost)
                self.assertEqual(self.stats["plans"],[scale])
        self.assertEqual(self.trip(net,scales=(1,3,8,16))[0],20)
        self.assertEqual(self.stats["plans"],[1])

    def test_planning_tree_is_frozen_until_a_failure(self):
        # Scale 16 would choose the reversible edge of length 12 at vertex 2.
        net = world([(0,2,10),(2,1,10),(2,1,12,"both"),(0,1,30,"both")])
        self.assertEqual(self.trip(net),(20,[0,1],[(0,1)]))
        self.assertEqual(self.stats["plans"],[1])

    def test_new_optimistic_distance_after_paid_failure(self):
        net = world([(0,2,1),(0,1,8),(2,1,3),(0,1,9,"both")])
        calls = []
        def plans(closed):
            self.assertIs(type(closed),frozenset)
            calls.append(closed)
            return Plan(net,1,closed)
        self.assertEqual(self.trip(net,[2],plans=plans),(9,[3],[(0,2)]))
        self.assertEqual(calls,[frozenset(),frozenset({2})])
        self.assertEqual(self.stats["plans"],[2,16])

    def test_local_failure_replan_accounts_for_prior_spend(self):
        # The new suffix via link 3 fits the soft limit but 1+12 exceeds 9*5/4.
        net = world([(0,2,1,"both"),(2,1,7),(0,1,9),(0,1,11,"both")])
        self.assertEqual(self.trip(net,[1],cap=F(5,4)),(11,[0,0,2],[]))
        self.assertEqual(self.stats["plans"],[1,1])

    def test_search_prunes_unreachable_and_over_budget_branches(self):
        net = world([(0,2,1),(0,1,10),(2,3,1),(2,4,1),(4,1,100),(2,1,8)])
        self.assertEqual(self.trip(net,cap=1,search_limit=2),(9,[0,5],[(0,5)]))
        self.assertEqual(self.stats["cutoffs"],0)

    def test_search_prefers_lower_vertex_id_over_tied_planned_prefix(self):
        net = world([(0,2,1),(0,1,10),(2,3,1),(2,4,1),(3,0,1),(4,0,1),(4,1,1)])
        self.assertEqual(self.trip(net),(3,[0,3,6],[(0,2)]))
        self.assertEqual(self.stats["planned"],0)
        self.assertEqual(self.trip(net,search_limit=0),(3,[0,3,6],[(0,3)]))

    def test_planned_prefix_beats_completed_single_label_search(self):
        # The direct link from 2 to 4 needs one check but consumes 3 of
        # 8 residual length units. The known return via 0 needs 6. Passing
        # through 3 costs only 2 and certifies the move with two checks.
        net = world([(0,2,1),(0,1,6),(2,3,1),(3,4,1),
                     (2,4,3),(4,0,1),(4,5,1),(5,1,1)])
        self.assertEqual(self.trip(net,[6],cap=F(9,5)),
                         (10,[0,2,3,5,1],[(0,2),(0,3)]))
        self.assertEqual(self.stats["cutoffs"],0)
        self.assertEqual(self.stats["planned"],1)

    def test_large_integer_chain_does_not_recurse_or_round(self):
        w = 10**400
        chain = [(0,2,w)] + [(i,i+1,w) for i in range(2,10000)] + [(10000,1,w)]
        self.assertEqual(self.trip(world(chain),cap=1),(10000*w,list(range(10000)),[]))
        self.assertEqual(self.stats["searches"],0)

    def test_last_extraction_counts_and_exact_tie_prefers_search(self):
        for limit in (0,1,2):
            self.assertEqual(self.trip(TRAP,search_limit=limit),(2,[0,2],[(0,2)]))
            self.assertEqual(self.stats["searches"],1)
            self.assertEqual(self.stats["cutoffs"],int(limit<2))
            self.assertEqual(self.stats["planned"],int(limit<2))

    def test_cutoff_stops_at_first_certified_shared_vertex(self):
        net = world([(0,2,1),(0,3,1),(2,4,1),(3,4,2),(4,1,1)])
        self.assertEqual(self.trip(net,cap=1,search_limit=0),(3,[0,2,4],[(0,2)]))
        self.assertEqual(self.trip(net,[2],cap=1,search_limit=0),(4,[1,3,4],[(0,2)]))
        self.assertEqual(self.stats["plans"],[16,16])

    def test_failed_probe_stops_batch_and_reuses_observations(self):
        net = world([(0,2,1),(0,1,10),(2,3,1),(3,4,1),(4,1,1),(3,1,6)])
        self.assertEqual(self.trip(net,[3,4],cap=1),
                         (8,[0,2,5],[(0,2),(0,3),(0,5)]))
        self.assertEqual(self.stats["plans"],[16,16])
        self.assertEqual(self.trip(net,[2],cap=1,search_limit=0),(10,[1],[(0,2)]))

    def test_validation_and_trivial_trip(self):
        self.assertEqual(travel(TRAP,0,0,None,None,None),0)
        for key,bad in (("cap",(True,1.0,0,F(2,3))),
                        ("soft",(False,None,1.25,0,F(4,5))),
                        ("search_limit",(True,-1,1.5)),
                        ("scales",((),(2,),(1,1),(1,3,2),(1,4),(True,),(1,2.0),[1]))):
            for value in bad:
                with self.subTest(key=key,value=value), self.assertRaises(ValueError):
                    self.trip(TRAP,**{key:value})
        with self.assertRaisesRegex(ValueError,"feasible"):
            self.trip(TRAP,[0,1])
        with self.assertRaisesRegex(ValueError,"plan"):
            self.trip(TRAP,plans=lambda closed: Plan(TRAP,1,{2}))
        with self.assertRaisesRegex(ValueError,"boolean"):
            travel(TRAP,0,1,lambda:(),None,lambda e:1)
        with self.assertRaisesRegex(ValueError,"disclosure"):
            travel(TRAP,0,1,lambda:{3},None,None)


class CompletionChecks(unittest.TestCase):
    def test_cli_rejects_incomplete_or_malformed_graph_suites(self):
        from checks.capped import main
        for sample,msg in ((("empty",(2,[],[])),"missing graphs"),
                           (("invalid",(2,[(0,1,1)],[])),"invalid")):
            with self.subTest(sample=sample), patch("sys.argv",["checks.capped"]), \
                    patch("checks.capped.families",return_value=[sample]), \
                    self.assertRaisesRegex(AssertionError,msg):
                main()

    def test_empty_and_nonempty_graphs(self):
        from checks.capped import RUNS, collect, sweep
        with self.assertRaises(ValueError):
            collect(0)
        self.assertEqual(sweep(2,[],[])["journeys"],0)
        counts = sweep(3,[(0,1,1),(0,2,9),(1,2,1)],[(1,0)]*3)
        self.assertEqual(counts["physical_worlds"],8)
        self.assertEqual(counts["feasible_pairs"],13)
        self.assertEqual(counts["journeys"],13*len(RUNS))
        self.assertGreater(counts["online_world_checks"],counts["moves"])
        self.assertGreater(counts["queries"],0)
        self.assertGreater(counts["cutoffs"],0)

    def test_witness_of_stranding_detected_before_disclosure(self):
        from checks.capped import sweep
        def unsafe(net,s,t,local,step,check,**kwargs):
            if (s,t)==(0,2) and not local():
                step(0)
                self.fail("unsafe move escaped the oracle")
            return travel(net,s,t,local,step,check,**kwargs)
        with patch("checks.capped.travel",unsafe), self.assertRaisesRegex(AssertionError,"strand"):
            sweep(3,[(0,1,1),(0,2,9),(1,2,1)],[(1,0)]*3)

    def test_actual_open_route_can_fail_cap_in_another_completion(self):
        from checks.worlds import Atlas, Trial
        atlas = Atlas(3,[(0,1,5),(0,2,9),(1,2,1)],[(1,1),(1,0),(1,0)])
        trial = Trial(atlas,0,2,atlas.full,"ratio",2,shortest=False)
        trial.local()
        # Actual cost would be 6. If link 2 fails, returning costs 19 > 2*9.
        with self.assertRaisesRegex(AssertionError,"ratio"):
            trial.step(0)


if __name__=="__main__":
    unittest.main()
