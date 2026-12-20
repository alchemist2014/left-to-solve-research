"""Examples for the scalable sufficient checks in experiments/GUARANTEES.md."""
from functools import lru_cache
import unittest

from ctp.certified import MODES, Plan, travel, _witness
from ctp.directed_world import Trip
from tests.test_guarantee import world, TRAP


class Certified(unittest.TestCase):
    def test_reversible_flags_distinguish_parallel_links(self):
        net = world([(0,2,1),(2,0,1),(0,2,9,"both"),(2,1,7)])
        self.assertEqual(list(net.reversible),[False,False,True,False])

    def run_trip(self,net,mode,failed=(),**kw):
        w = Trip(net,0,failed)
        q = []
        def check(e):
            q.append((len(w.steps),e))
            return w.check(e)
        cost = travel(net,0,1,w.local,w.step,check,mode=mode,**kw)
        self.assertEqual(cost,w.cost if w.pos==1 else None)
        return cost,w.steps,q

    def test_immutable_protocol(self):
        self.assertEqual(tuple(MODES),("whole","optimal","quarter","double","safe","cautious","local"))

    def test_irreversible_fork(self):
        for mode in MODES[:5]:
            self.assertEqual(self.run_trip(TRAP,mode,[2,3]),(6,[1],[(0,2),(0,3)]))
        for mode in MODES[5:]:
            self.assertEqual(self.run_trip(TRAP,mode,[2,3]),(6,[1],[]))

    def test_one_mandatory_link_per_step(self):
        net = world([(0,2,1),(2,3,1),(3,1,1)])
        self.assertEqual(self.run_trip(net,"whole"),(3,[0,1,2],[(0,1),(0,2)]))
        for mode in MODES[1:]:
            self.assertEqual(self.run_trip(net,mode),(3,[0,1,2],[]))

    def test_batch_ends_at_shared_vertex(self):
        net = world([(0,2,1),(0,3,1),(2,4,1),(3,4,2),(4,1,1)])
        for mode in ("optimal","quarter"):
            self.assertEqual(self.run_trip(net,mode),(3,[0,2,4],[(0,2)]))
            self.assertEqual(self.run_trip(net,mode,[2]),(4,[1,3,4],[(0,2)]))
        self.assertEqual(self.run_trip(net,"whole"),(3,[0,2,4],[(0,2),(0,4)]))

    def test_direct_return_at_budget_equality(self):
        net = world([(0,2,1,"both"),(0,1,9),(2,1,7)])
        for mode in ("quarter","double","safe"):
            self.assertEqual(self.run_trip(net,mode,[2]),(11,[0,0,1],[]))
        self.assertEqual(self.run_trip(net,"optimal",[2]),(9,[1],[(0,2)]))

    def test_return_witness_can_spend_budget(self):
        net = world([(0,2,1),(0,1,12),(2,1,10),(2,3,1),(3,0,1)])
        self.assertEqual(self.run_trip(net,"quarter",[2]),(12,[1],[(0,2)]))
        self.assertEqual(self.run_trip(net,"double",[2]),(15,[0,3,4,1],[(0,3)]))
        self.assertEqual(self.run_trip(net,"double",[3]),(11,[0,2],[(0,3),(0,2)]))
        self.assertEqual(self.run_trip(net,"double",[2],search_limit=0),(12,[1],[(0,2)]))
        self.assertEqual(self.run_trip(net,"safe",[2]),(15,[0,3,4,1],[(0,3)]))
        self.assertEqual(self.run_trip(net,"safe",[2],search_limit=0),(12,[1],[(0,2)]))

    def test_biased_local_can_strand(self):
        net = world([(0,2,1),(0,1,500000),(2,1,1)])
        self.assertEqual(self.run_trip(net,"local",[2]),(None,[0],[]))
        self.assertEqual(self.run_trip(net,"cautious",[2]),(500000,[1],[(0,2)]))

    def test_later_failure_during_segment(self):
        net = world([(0,2,1),(0,3,2),(2,4,1),(3,4,2),(4,1,1),(4,5,1),(5,1,2),(2,5,5)])
        cost,steps,checks = self.run_trip(net,"optimal",[4,7])
        self.assertEqual((cost,steps),(5,[0,2,5,6]))
        self.assertIn((0,4),checks)

    def test_plans_bound_to_trip(self):
        calls = []
        @lru_cache(4)
        def plans(closed):
            calls.append(closed)
            return Plan(TRAP,1,closed)
        for m in MODES:
            self.run_trip(TRAP,m,[2],plans=plans)
        self.assertEqual(calls,[frozenset(),frozenset({2})])
        with self.assertRaisesRegex(ValueError,"plan"):
            self.run_trip(TRAP,"double",plans=lambda _:plans(frozenset([1])))

    def test_heap_target_and_tie(self):
        net = world([(0,2,1),(2,4,2),(2,3,2),(2,3,1),(3,4,2),(4,1,1)])
        def route(targets,seen=(),cap=128):
            return _witness(net,2,set(targets),set(seen),set(),cap)
        self.assertEqual(route([3,4]),[3])
        self.assertEqual(route([3,4],[1]),[1])
        self.assertEqual(route([3,4],[1,2]),[2])
        self.assertEqual(route([1],[2,4]),[2,4,5])
        self.assertIsNone(route([0]))
        self.assertIsNone(route([3],cap=1))

    def test_controls_and_limits(self):
        for mode in MODES:
            self.assertEqual(travel(TRAP,0,0,None,None,None,mode=mode),0)
        for m in ("invalid",1,None):
            with self.assertRaises(ValueError):
                self.run_trip(TRAP,m)
        for n in (-1,True,1.5):
            with self.assertRaises(ValueError):
                self.run_trip(TRAP,"safe",search_limit=n)
        with self.assertRaisesRegex(ValueError,"feasible"):
            self.run_trip(TRAP,"safe",[0,1])


if __name__=="__main__":
    unittest.main()
