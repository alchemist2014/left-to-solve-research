"""Checks for the practical shortest-route prelude and two baselines."""
import unittest

from ctp.graph import Graph
from ctp.sim import audit, replay, simulate
from ctp.guard import guarded, restart, replan


class Policies(unittest.TestCase):
    def check(self, edges, failed, strategy, k=None, target=0):
        g = Graph(1+max(max(u,v) for u,v,_ in edges), edges)
        w = simulate(g,g.n-1,target,failed,14,strategy=strategy,k=k)
        self.assertEqual(w.length,audit(g,g.n-1,target,failed,w.log))
        replay(g,g.n-1,target,w.log,14,strategy=strategy,k=k)
        return w

    def test_clear(self):
        g = [(3,1,93),(1,0,2),(3,2,96),(2,0,1)]
        for fn in (guarded,restart,replan):
            self.assertEqual(self.check(g,set(),fn,2).length,95)
            self.assertEqual(self.check(g,set(),fn,0,target=3).length,0)

    def test_nearby_detour(self):
        edges = [(3,1,95),(1,0,1),(1,2,3),(2,0,2),(3,0,110)]
        for fn in (guarded,replan):
            self.assertEqual(self.check(edges,{1},fn,3).length,100)
        self.assertEqual(self.check(edges,{1},restart,3).length,290)

    def test_rewind_and_switch(self):
        edges = [(3,1,99),(1,0,1),(3,2,100),(2,0,1)]
        w = self.check(edges,{1},guarded,2)
        self.assertEqual([a for a in w.log], [(0,True),(1,False),(0,True),(2,True),(3,True)])
        self.assertTrue(any(msg[0] == "switch" for msg in w.notes))
        self.assertEqual(w.length,299)

    def test_all_failures_observed(self):
        edges = [(3,1,99),(1,0,1),(3,2,100),(2,0,1)]
        self.assertEqual(self.check(edges,{1},guarded,1).length,299)

    def test_residual_ids_are_explicit(self):
        edges = [(4,1,99),(1,0,1),(4,2,100),(2,0,1),(4,3,101),(3,0,1)]
        w = simulate(Graph(5,edges),4,0,{1,3},0,strategy=guarded,k=2)
        physical = next(n[1] for n in w.notes if n[0] == "residual-edge-map")
        self.assertEqual(physical,(0,2,3,4,5))
        self.assertEqual([physical[n[2]] for n in w.notes if n[0]=="blocked"],[3])

    def test_loops_and_parallel(self):
        edges = [(1,1,1),(1,0,3),(1,0,5)]
        for fn in (guarded,restart,replan):
            self.assertEqual(self.check(edges,{1},fn,2).length,5)

    def test_no_route(self):
        for fn in (guarded,restart,replan):
            with self.assertRaisesRegex(ValueError, "route"):
                self.check([(1,0,1)],{0},fn,1)


if __name__ == "__main__":
    unittest.main()
