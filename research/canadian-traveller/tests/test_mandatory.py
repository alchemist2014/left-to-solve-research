"""Mixed-link graphs with status shared by both directions."""
from itertools import combinations, product
from random import Random
import unittest

from ctp.graph import Graph
from ctp.mandatory import Network, Forecast, travel, route_budget
from ctp.directed_world import Trip


def walk(net,s,t,f,penalty=0,advance=True,k=1):
    w = Trip(net,s,f)
    ok = travel(net,s,t,w.local,w.step,w.check if advance else None,
                penalty=penalty, k=k)
    assert ok == (w.pos==t)
    return w


def reachable(net,t,blocked):
    seen,stack = {t},[t]
    while stack:
        for v,_,e in net.incoming[stack.pop()]:
            if v not in seen and e not in blocked:
                seen.add(v)
                stack.append(v)
    return seen


def check_index(net,t,blocked):
    pred = Forecast(net,t,blocked)
    live = reachable(net,t,blocked)
    paths = {v:set() for v in live}
    for e in range(len(net.graph.edges)):
        for u in live-reachable(net,t,set(blocked)|{e}):
            paths[u].add(e)
    for u in range(net.graph.n):
        assert pred.reachable(u) == (u in live)
        if u not in live:
            continue
        assert set(pred.mandatory(u))==paths[u]
        for v,_,e in net.out[u]:
            if v not in live or e in blocked or v==u:
                continue
            assert set(pred.introduced(u,v))==paths[v]-paths[u]
            assert (pred.critical[u]==e)==(e in paths[u])
    return pred


class OneFailure(unittest.TestCase):
    def test_trap(self):
        net = Network(Graph(3,[(0,1,1),(1,2,1),(0,2,5)]), [(1,0),(1,1),(1,0)])
        self.assertEqual(walk(net,0,2,{1},advance=False).pos,1)
        w = walk(net,0,2,{1})
        self.assertEqual((w.cost,w.checks,w.steps),(5,[(0,1)],[2]))
        self.assertEqual(walk(net,0,2,{},4).steps,[2])
        self.assertEqual(walk(net,0,2,{},None).steps,[2])
        self.assertEqual(route_budget(net,0,2,0),[2])
        self.assertEqual(route_budget(net,0,2,1),[0,1])

    def test_chain_witness_and_promise(self):
        net = Network(Graph(5,[(0,1,1),(1,2,1),(2,3,1),(0,3,5),(3,4,1)]),[(1,0)]*5)
        d = check_index(net,4,set())
        self.assertEqual(list(d.introduced(0,1)),[1,2])
        self.assertEqual(set(d.mandatory(0)),{4})
        self.assertEqual(walk(net,0,4,{}).checks,[(0,1),(0,2)])
        self.assertEqual(walk(net,0,4,{1}).checks,[(0,1)])
        self.assertEqual(walk(net,0,4,{0}).checks,[])
        self.assertEqual(walk(net,0,4,{},k=0).checks,[])

    def test_no_safe_route_without_a_query(self):
        net = Network(Graph(4,[(0,1,1),(1,3,1),(0,2,3),(2,3,1)]), [(1,0)]*4)
        self.assertIsNone(route_budget(net,0,3,0))
        self.assertEqual(route_budget(net,0,3,1), [0,1])
        for blocked in [set(),{0},{1},{2},{3}]:
            trip = walk(net,0,3,blocked)
            self.assertEqual(trip.pos,3)
            self.assertLessEqual(len(trip.checks),1)

    def test_no_promise_for_two(self):
        net = Network(Graph(3,[(0,1,1),(1,2,1),(1,2,1),(0,2,6)]), [(1,0)]*4)
        w = walk(net,0,2,{1,2},k=2)
        self.assertEqual((w.pos,w.steps,w.checks),(1,[0],[]))
        self.assertEqual(walk(net,0,2,{1},k=2).pos,2)

    def test_query_budget_tradeoff(self):
        g = Graph(6, [(0,1,1),(1,2,1),(2,5,1),(0,3,1),(3,4,1),(4,5,2)])
        net = Network(g, [(1,0)]*6)
        self.assertIsNone(route_budget(net,0,5,1))
        self.assertEqual(route_budget(net,0,5,2), [0,1,2])
        for i in range(6):
            w = walk(net,0,5,{i},penalty=None)
            self.assertEqual(w.pos,5)
            self.assertLessEqual(len(w.checks),2)
        g = Graph(5, [(0,4,10),(0,1,4),(1,4,5),(0,2,1),(2,3,1),(3,4,1)])
        net = Network(g, [(1,0)]*6)
        self.assertEqual([route_budget(net,0,4,i) for i in range(3)],
                         [[0],[1,2],[3,4,5]])

    def test_small_graphs(self):
        edges = [(u,v,1+e%3) for e,(u,v) in enumerate(combinations(range(4),2))]
        for f in product(((0,0),(0,1),(1,0),(1,1)),repeat=6):
            check_index(Network(Graph(4,edges),f),0,set())

    def test_loops_parallel_unreachable(self):
        rnd=Random(703)
        for _ in range(200):
            n = rnd.randrange(2,12)
            edges = [(rnd.randrange(n),rnd.randrange(n),rnd.randrange(1,10))
                     for _ in range(rnd.randrange(35))]
            features = [(rnd.randrange(2),rnd.randrange(2)) for _ in edges]
            net=Network(Graph(n,edges),features)
            blocked={e for e in range(len(edges)) if rnd.random()<.08}
            check_index(net,rnd.randrange(n),blocked)

    def test_deep_index(self):
        n=5200
        graph=Graph(n,((i,i+1,1) for i in range(n-1)))
        d=Forecast(Network(graph,[(1,0)]*(n-1)),n-1,set())
        self.assertEqual(len(list(d.mandatory(0))),n-1)

    def test_validation(self):
        g = Graph(2,[(0,1,1)])
        for flag in ([], [(0,2)], [(1,)], [(1,0)]*2):
            with self.assertRaises(ValueError):
                Network(g,flag)
        net=Network(g,[(1,0)])
        with self.assertRaises(ValueError):
            Forecast(net,1,[0, False])
        with self.assertRaises(ValueError):
            Trip(net,0,[0, False])
        with self.assertRaises(ValueError):
            Forecast(net,1,set()).reachable(-1)
        self.assertEqual(walk(net,0,0,{},k=0).cost,0)
        self.assertIsNone(route_budget(net,1,0,0))
        self.assertEqual(route_budget(net,0,0,0),[])
        with self.assertRaises(ValueError):
            route_budget(net,0,1,-1)
        with self.assertRaises(ValueError):
            walk(net,0,1,{},penalty=-4)
        with self.assertRaises(ValueError):
            walk(net,0,1,{0},k=0)


if __name__=="__main__":
    unittest.main()
