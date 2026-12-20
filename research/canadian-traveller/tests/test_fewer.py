"""Physical distance, cache and certificate checks for FEWER_CHECKS.md."""
from functools import lru_cache
import unittest

from ctp.certified import PRICES, Plan, travel
from ctp.directed_world import Trip
from tests.test_guarantee import world


class ScoreTests(unittest.TestCase):
    def run_price(self,net,key,closed=(),mode="safe",plans=None,limit=65536):
        trip = Trip(net,0,closed)
        actual = travel(net,0,1,trip.local,trip.step,trip.check,mode=mode,
                        pricing=key,plans=plans,search_limit=limit)
        self.assertEqual(trip.pos,1)
        self.assertEqual(actual,trip.cost)
        return actual,trip.steps,trip.checks

    def test_fixed_keys(self):
        self.assertEqual(PRICES,("plain","previous","flat100","flat500","scale3","scale8","scale16"))

    def test_one_way_and_reversible_to_postdominator(self):
        net = world([(0,1,4000),(0,1,25000,"both")])
        plan = Plan(net,1,[])
        self.assertEqual(plan.parent[0],1)
        costs = (4000,4000,14000,25000,12000,25000,25000)
        for k,d in list(zip(PRICES,costs))*2:
            with self.subTest(pricing=k):
                pred,score = plan.scored(k)
                self.assertEqual(score[0],d)
                e = 1 if d==25000 else 0
                self.assertEqual(pred[0],e)
                self.assertEqual(self.run_price(net,k,plans=lambda _:plan),
                                 (net.graph.edges[e][2],[e],[]))
        self.assertEqual(len(plan.trees),7)

    def test_first_failure_triggers_replan(self):
        net = world([(0,2,10),(0,1,200000,"both"),(2,1,8)])
        @lru_cache(None)
        def plans(closed):
            return Plan(net,1,closed)
        for key in PRICES:
            self.assertEqual(self.run_price(net,key,[2],plans=plans),
                             (200000,[1],[(0,2)]))
            self.assertEqual(self.run_price(net,key,plans=plans),
                             (18,[0,2],[(0,2)]))
        self.assertEqual(plans.cache_info().misses,2)
        self.assertEqual(plans(frozenset()).scored("previous")[1][0],100018)

    def test_cap_counts_new_settled_vertices(self):
        net = world([(0,2,1),(0,1,1000000,"both"),(2,1,1000),(2,3,1),(3,0,1)])
        for key in PRICES:
            self.assertEqual(self.run_price(net,key,limit=1),(1001,[0,2],[(0,2)]))
            self.assertEqual(self.run_price(net,key,limit=2),(1001,[0,2],[(0,3)]))

    def test_large_score_and_nonshared_reversal(self):
        w = 2**60+1
        net = world([(0,1,w),(1,0,w-1),(0,1,w+1,"both")])
        plan = Plan(net,1,[])
        self.assertEqual(plan.scored("scale16")[1][0],w+1)
        self.assertEqual(self.run_price(net,"scale16"),(w+1,[2],[]))
        self.assertEqual(Plan(net,1,[2]).scored("scale16")[1][0],16*w)

    def test_reject_wrong_mode_or_config(self):
        net = world([(0,1,1)])
        for key in ("",12,"full",True,"scale1"):
            with self.assertRaises(ValueError):
                self.run_price(net,key)
        for mode in ("whole","optimal","cautious","quarter","double","local"):
            with self.assertRaises(ValueError):
                self.run_price(net,"scale3",mode=mode)
        with self.assertRaises(ValueError):
            Plan(net,1,[]).scored("unit")
