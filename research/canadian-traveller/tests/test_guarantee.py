"""Continuation tests using direct examples and closes chosen without input leaks."""
from fractions import Fraction as F
from math import inf, nan
import unittest

from ctp.directed_world import Trip
from ctp.graph import Graph
from ctp.guarantee import evaluate, travel
from ctp.mandatory import Network


def world(rows):
    """In order, unit orientation unless marked both. s=0, t=1, v=2."""
    n = max(max(u, v) for u, v, *_ in rows) + 1
    return Network(Graph(n,[r[:3] for r in rows]),[(1,int(len(r)==4)) for r in rows])


FORK = world([(0,2,1),(0,3,1),(0,4,1),(2,3,3),(2,4,6),(3,1,1),(4,1,19)])
TRAP = world([(0,2,1),(0,1,6),(2,1,1),(2,1,2)])
RETURN = world([(0,2,F(1,3),"both"),(0,1,F(5,6)),(2,1,F(1,4))])


class Formula(unittest.TestCase):
    def values(self,net,nopen,spent,add,ratio,blocked=()):
        vals = []
        for obj,expected in (("excess",add),("ratio",ratio),
                             ("arrival",inf if add==inf else 0)):
            r = evaluate(net,0,1,2,spent,range(nopen),blocked,objective=obj)
            self.assertEqual(r.value,expected)
            if obj!="arrival" or expected==inf:
                self.assertIsInstance(r.path,tuple)
                vals.append(r.path)
        return vals

    def test_different_adversaries(self):
        self.assertEqual(self.values(FORK,5,1,6,F(5,2)),[(2,6),(1,5)])
        self.values(FORK,5,1,6,F(13,10),[5])

    def test_verified_prefix_may_cross_deleted_bottleneck(self):
        net = world([(0,2,1),(0,3,1),(0,4,1),(2,3,1),(3,4,10),(3,1,1),(4,1,9)])
        self.assertEqual(self.values(net,5,1,11,F(21,10))[1],(2,6))

    def test_multiple_contacts(self):
        net = world([(0,2,2),(0,3,2),(2,3,7),(2,4,4),(3,4,3),(4,1,4)])
        self.values(net,4,2,1,F(10,9))

    def test_actual_cost_exceeds_verified_shortcut(self):
        net = world([(0,3,1),(3,2,3),(0,2,1),(2,1,2)])
        self.values(net,3,4,3,F(2))

    def test_latest_deadline_replaces_a_queued_label(self):
        net = world([(0,2,1),(2,1,100),(0,3,20),(3,1,10),(3,1,1)])
        r = evaluate(net,0,1,2,1,range(5),())
        self.assertEqual((r.value,r.path),(80,(2,4)))

    def test_tight_equality(self):
        net = world([(0,2,1),(0,3,2),(2,3,1),(3,1,1)])
        self.values(net,3,1,0,F(1))

    def test_return_shared_status(self):
        self.assertEqual(RETURN.graph.scale,12)
        self.values(RETURN,2,4,8,F(9,5))

    def test_unlimited_closures(self):
        self.assertEqual(self.values(TRAP,2,1,inf,inf),[(1,)]*3)
        self.values(TRAP,3,1,0,F(1))

    def test_no_completion(self):
        for obj in ("excess","arrival","ratio"):
            with self.assertRaisesRegex(ValueError,"feasible"):
                evaluate(TRAP,0,1,2,1,[0],[1,2,3],objective=obj)

    def test_long_chain_and_extreme_weights(self):
        n = 10000
        w = 10**400
        g = Graph(n,((i,i+1,w) for i in range(n-1)))
        net = Network(g,[(1,0)]*(n-1))
        for obj,expected in (("excess",0),("ratio",1),("arrival",0)):
            r = evaluate(net,0,n-1,1,w,[0],[],objective=obj)
            self.assertEqual(r.value,expected)
            if obj!="arrival":
                self.assertEqual(r.path,tuple(range(n-1)))

    def test_invalid(self):
        valid = dict(net=TRAP,s=0,t=1,v=2,spent=1,opened=[0],closed=[])
        for kw in (dict(v=3),dict(t=0),dict(spent=0),dict(spent=-1),dict(spent=True),
                   dict(spent=1.0),dict(opened=[]),dict(opened=[99]),dict(closed=[True]),
                   dict(closed=[0]),dict(objective="regret")):
            with self.subTest(kw), self.assertRaises(ValueError):
                evaluate(**{**valid,**kw})


class Simulation(unittest.TestCase):
    def trip(self,net,failed,objective="arrival",limit=None):
        w = Trip(net,0,failed)
        cost = travel(net,0,1,w.local,w.step,w.check,objective=objective,limit=limit)
        self.assertEqual((cost,w.pos),(w.cost,1))
        return w.steps,w.checks

    def test_parallel_exits(self):
        for obj,b in (("arrival",None),("excess",0),("ratio",1)):
            for failed,moves,queries in (([2,3],[1],[(0,2),(0,3)]),
                                         ([2],[0,3],[(0,2),(0,3)]),
                                         ([3],[0,2],[(0,2)])):
                self.assertEqual(self.trip(TRAP,failed,obj,b),(moves,queries))

    def test_ratio_and_excess_thresholds(self):
        for obj,b in (("excess",8),("ratio",F(9,5))):
            self.assertEqual(self.trip(RETURN,[2],obj,b),([0,0,1],[]))
            self.assertEqual(self.trip(RETURN,[2],obj,b-F(1,100)),([1],[(0,2)]))
            self.assertEqual(self.trip(RETURN,[],obj,b-F(1,100)),([0,2],[(0,2)]))

    def test_delayed_and_avoided_queries(self):
        net = world([(0,2,1),(2,3,1),(2,4,2),(3,1,1),(4,1,1)])
        self.assertEqual(self.trip(net,[3]),([0,2,4],[(2,3)]))
        self.assertEqual(self.trip(net,[4]),([0,1,3],[(2,3)]))
        self.assertEqual(self.trip(net,[1,3]),([0,2,4],[]))

    def test_query_nearest_first(self):
        net = world([(0,2,1),(0,1,10),(2,3,1),(3,1,1)])
        self.assertEqual(self.trip(net,[]),([0,2,3],[(0,2),(0,3)]))
        self.assertEqual(self.trip(net,[3]),([1],[(0,2),(0,3)]))
        self.assertEqual(self.trip(net,[2]),([1],[(0,2)]))

    def test_no_route_or_already_there(self):
        self.assertEqual(travel(TRAP,0,0,None,None,None),0)
        with self.assertRaisesRegex(ValueError,"feasible"):
            self.trip(TRAP,[0,1])

    def test_invalid_promise(self):
        for obj,x in (("ratio",0),("ratio",nan),("ratio",1.0),("ratio",None),
                      ("arrival",4),("excess",-1),("other",0),("excess",False)):
            with self.subTest(obj=obj,limit=x), self.assertRaises(ValueError):
                self.trip(TRAP,[],obj,x)
        with self.assertRaisesRegex(ValueError,"disclosure"):
            travel(TRAP,0,1,lambda:{3},None,None)
        with self.assertRaisesRegex(ValueError,"boolean"):
            travel(TRAP,0,1,lambda:(),None,lambda e:1)


if __name__=="__main__":
    unittest.main()
