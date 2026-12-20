"""Single-closure loss and sensing tradeoff."""
from fractions import Fraction
import unittest

from ctp.graph import Graph
from ctp.directed_world import Trip
from ctp.mandatory import Forecast, Network
from ctp.risk import plan, exposure_tree
from checks.directed import reachable
from checks.risk import alternative


class Risk(unittest.TestCase):
    def setUp(self):
        self.g = Graph(3,[(0,1,3),(1,2,1),(0,2,6)])
        self.net=Network(self.g,[(1,0)]*3)

    def test_ordering(self):
        d = Forecast(self.net,2,())
        self.assertEqual(exposure_tree(d,1,4)[0],0)
        self.assertEqual(exposure_tree(d,1,1)[0],0)
        self.assertEqual(exposure_tree(d,4,1)[0],2)
        with self.assertRaises(ValueError):
            exposure_tree(d,4,0)

    def test_choice(self):
        r=plan(self.net,0,2,[0,5,0])
        self.assertEqual((r.path,r.value),((2,),6))
        r=plan(self.net,0,2,[0,Fraction(1,3),0])
        self.assertEqual((r.path,r.at_risk,r.value),((0,1),(1,),Fraction(13,3)))
        r=plan(self.net,0,2,[0,5,0],[None,1,None])
        self.assertEqual((r.queries,r.query_cost,r.loss,r.value),((1,),1,0,5))

    def test_promise(self):
        net=Network(Graph(2,[(0,1,1)]),[(1,0)])
        self.assertEqual(plan(net,0,1,[0]).value,1)
        with self.assertRaises(ValueError):
            plan(net,0,1,[1])
        with self.assertRaises(ValueError):
            plan(net,1,0,[0])
        for inputs in [([1,-1,1],None),([0,0],None),([0,0,0],[0,0])]:
            with self.assertRaises(ValueError):
                plan(self.net,0,2,*inputs)
        self.assertEqual(plan(net,0,0,[1]).value,0)

    def test_mixed_purchase_and_loss(self):
        g = Graph(5,[(0,1,1),(1,2,1),(2,3,1),(0,3,100),(3,4,1)])
        flags = [(1,0)]*5
        net = Network(g,flags)
        losses = [0,4,2,0,0]
        worlds = [reachable(g,flags,4,e) for e in range(5)]
        for price in (4,2):  # A tied price leaves link 2 unpurchased.
            prices = [None,1,price,None,None]
            result = plan(net,0,4,losses,prices)
            optimum,_ = alternative(g,flags,0,4,worlds,losses,prices)
            self.assertEqual(result.path,(0,1,2,4))
            self.assertEqual((result.queries,result.at_risk),((1,),(2,)))
            self.assertEqual((result.distance,result.query_cost,result.loss),(4,1,2))
            self.assertEqual((result.value,optimum),(7,7))
            trip = Trip(net,0,())
            trip.local()
            for e in result.queries:
                self.assertTrue(trip.check(e))
            self.assertEqual(trip.checks,[(0,1)])
            for e in result.path:
                trip.local()
                trip.step(e)
            self.assertEqual((trip.pos,trip.cost),(4,result.distance))
            self.assertEqual(sum(prices[e] for e in result.queries),result.query_cost)
            self.assertEqual(sum(losses[e] for e in result.at_risk),result.loss)
            self.assertIn(0,worlds[2])
            self.assertNotIn(1,worlds[2])

    def test_incident_check_before_disclosure(self):
        for e in (0,1):
            trip = Trip(self.net,1,{0})
            with self.assertRaises(AssertionError):
                trip.check(e)
            self.assertFalse(trip.checks)
            self.assertFalse(trip.seen)
            self.assertTrue(trip.check(2))
