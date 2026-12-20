"""Adversarial examples for reservation logic and exact arithmetic."""
from fractions import Fraction
from random import Random
import unittest

from ctp.graph import Graph, shortest
from ctp.bridge import BridgeTraveller, Support, navigate, RATIO, grid_bits
from ctp.sim import World, audit, replay, simulate
from ctp.schedule import shift


class Tape:
    def __init__(self, draws):
        self.draws = iter(draws)

    def getrandbits(self, bits):
        j = next(self.draws, 0)
        assert 0 <= j < 1 << bits
        return j


class TestBridge(unittest.TestCase):
    def check_phase(self, s, edges, blocked, length, expected, cap=40, k=None, draws=()):
        n = 1 + max(max(u, v) for u, v, _ in edges)
        graph = Graph(n, edges)
        world = World(graph, s, 0, blocked)
        tr = BridgeTraveller(graph, s, 0, world.attempt,
                             bitsource=Tape(draws), notes=world.notes, k=k)
        self.assertTrue(tr.phase(Fraction(cap)))
        self.assertEqual(audit(graph, s, 0, blocked, world.log), length)
        self.assertEqual(world.length, length)
        self.assertEqual(world.position, 0)
        self.assertEqual([e for e, ok in world.log if not ok], expected)
        self.assertEqual(tr.known, set(expected))
        return world

    def test_new_bridge_after_prefix_pair(self):
        # t=0, x=1, a=2, b=3, z=4, s=5. A cycle loses two edges.
        # The direct reservation x survives. Its new boundary is unmarked.
        edges = [(2,1,1),(2,3,1),(3,0,2),(1,0,2),(5,2,29),(5,1,33),(5,4,32),(4,0,4)]
        w = self.check_phase(5, edges, {0,2,3}, 162, [0,2,3], draws=(1,))
        self.assertEqual([e for e, ok in w.log][:5], [4, 0, 1, 2, 1])
        self.assertEqual([a[1] for a in w.notes if a[0] == "entry"], [1,1,4])

    def test_old_support_not_new(self):
        # t=0, x=1, a=2, b=3, z=4, s=5. After deletion d_t(a)=14>10.
        edges = [(5,1,31),(1,2,1),(2,0,2),(2,3,5),(3,0,9),(5,4,34),(4,0,5)]
        self.check_phase(5, edges, {2,4}, 113, [2,4])
        self.check_phase(5, edges, {2}, 46, [2])

    # t=0,x=1,a=2,b=3,c=4,g=5,u=6,v=7,z=8,s=9.
    gates = [(9,1,31),(1,2,1),(1,3,1),(3,2,1),(2,4,1),(4,5,2),
             (5,6,1),(6,0,1),(5,7,4),(7,0,5),(9,8,34),(8,0,5)]

    def test_anchor_advances_during_forced_trial(self):
        w = self.check_phase(9, self.gates, {1,7}, 47, [1,7])
        self.assertEqual([a.edge for a in w.log], [0,1,2,3,4,5,6,7,6,8,9])

    def test_retire_crossed_gates(self):
        w = self.check_phase(9, self.gates, {1,7,9}, 121, [1,7,9])
        self.assertEqual([a[1] for a in w.notes if a[0] == "entry"], [1,8])

    def test_bridge_endpoint_replacement(self):
        # There are two cheap gates. Choosing the last bypasses blocked 2,3.
        edges = [(4,1,33),(1,2,4),(2,3,2),(3,0,2),(4,2,27),(4,3,29)]
        w = self.check_phase(4, edges, {2}, 31, [], draws=(1,1,1))
        self.assertEqual([a[1] for a in w.notes if a[0] == "entry"], [1])
        self.assertEqual([a.edge for a in w.log], [5,3])

    def test_random_tape_and_replay(self):
        graph = Graph(10, self.gates)
        for seed in range(50):
            failed = {1,7,9}
            w = simulate(graph, 9, 0, failed, seed, strategy=navigate, k=3)
            replay(graph, 9, 0, w.log, seed, strategy=navigate, k=3)
            self.assertEqual(audit(graph, 9, 0, failed, w.log), w.length)
            self.assertGreaterEqual(w.length, 39)

    def test_zero_budget_and_empty(self):
        g = Graph(3, [(0,1,2),(0,2,8),(1,2,5)])
        self.assertEqual(simulate(g,0,2,[],13,strategy=navigate,k=0).length,7)
        self.assertEqual(simulate(g,2,2,[2],4,strategy=navigate,k=1).log,[])
        with self.assertRaises(ValueError):
            simulate(g,0,2,[0],7,strategy=navigate,k=0)
        with self.assertRaisesRegex(ValueError, "route"):
            simulate(g,0,2,[0,1],7,strategy=navigate,k=2)

    def test_positive_integer_scaling(self):
        for a in (1, 2**1300):
            g = Graph(3, [(0,1,3*a),(1,2,1*a),(0,2,10*a)])
            w = simulate(g,0,2,[1],15,strategy=navigate,k=1)
            self.assertEqual(w.length, 16*a)
        g = Graph(3, [(0,1,Fraction(3,11)),(1,2,Fraction(1,11)),(0,2,Fraction(10,11))])
        self.assertEqual(simulate(g,0,2,[1],15,strategy=navigate,k=1).length,16)

    def test_finite_shift(self):
        for bits in (3, 5, 6, 8):
            m = 1 << bits
            q = m*m
            for j in range(m):
                u = shift(j, bits, RATIO)
                ideal_power = Fraction(4, 3)**j
                self.assertLessEqual(ideal_power, u**m)
                self.assertLessEqual(u**m, ideal_power*Fraction(q+1, q)**(2*m))
                self.assertLess(u, RATIO)
        g = Graph(2, [(0,1,1)]*60)
        b = grid_bits(g, 16)
        self.assertLess(1 << (b-1), 128 * 16 * 122)
        self.assertGreaterEqual(1 << b, 128 * 16 * 122)


class TestSupport(unittest.TestCase):
    def test_parallel_edges_and_loop(self):
        g = Graph(4, [(0,1,2),(1,2,1),(1,2,4),(2,3,1),(3,3,1)])
        j = Support(g, shortest(g,0,set(),cutoff=10),set(),10)
        self.assertEqual(set(j.bridges), {0,3})
        self.assertEqual(j.detour(2,1), [2,0])
        self.assertTrue(j.internal(0, 1))
        self.assertFalse(j.internal(3, 1))

    def test_boundary_tie(self):
        g = Graph(3, [(0,1,9),(1,2,1),(0,2,9)])
        for q in (9,10):
            j = Support(g, shortest(g,0,set(),cutoff=q),set(),q)
            self.assertEqual((1 in j.edges), q == 10)
            self.assertEqual(set(j.bridges), {0,2} if q == 9 else set())

    def test_linear_stack(self):
        n = 5000
        g = Graph(n, [(i,i+1,1) for i in range(n-1)])
        j = Support(g, shortest(g,0,set()),set(),n)
        self.assertEqual(len(j.bridges), n-1)
        self.assertTrue(j.internal(0,n-2))
        self.assertEqual(j.path_options({n-1}, [], Random(1)), n-1)


if __name__ == '__main__':
    unittest.main()
