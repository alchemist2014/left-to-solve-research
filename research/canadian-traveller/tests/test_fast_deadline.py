"""Accelerated one-failure search versus direct physical-link deletions."""
from fractions import Fraction as F
from math import inf
from random import Random
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from checks.deadline import graph, maps
from ctp.deadline import build
from ctp.fast_deadline import Source, Target, Problem
from ctp.mandatory import Forecast
from experiments.deadline_roads import load


class Fast(unittest.TestCase):
    def compare(self, net, s, t, compact=False, roads=None, original=None):
        raw = net if original is None else original
        a,b = (s,t) if roads is None else (roads.vertices[s],roads.vertices[t])
        index = Target(net,t,[s],roads=roads,scales=(2,10))
        problem = Problem(index,Source(net,s,compact=compact))
        lower = problem.best(None)
        f = Forecast(raw,b,())
        tree = f.tree(None)
        u, count, length = a, -f.count[a], 0
        while u!=b:
            e = tree[u]
            count += int(f.critical[u]==e)
            length += raw.graph.edges[e][2]
            u = raw.graph.other(e,u)
        self.assertEqual((len(lower.queries),lower.length),(count,length))
        data = maps(raw)
        for g in (1,F(11,10),F(5,4),F(3,2),2,3):
            expected = build(raw,a,b,ratio=g)
            plan = problem.best(g)
            self.assertEqual((len(plan.queries),plan.length),(expected.cost,expected.length))
            self.assertEqual(plan,problem.evaluate(plan.path,g))
            self.assertEqual(len(plan.queries),len(set(plan.queries)))
            if original is not None:
                u,steps = s,[]
                for e in plan.path:
                    steps.extend(roads.expand(e,u))
                    u = net.graph.other(e,u)
            else:
                steps = plan.path
            v,travel,checks = a,0,[]
            for e in steps:
                tail = data[e]
                if tail[a][b]<inf and (tail[v][b]==inf or travel+tail[v][b]>g*tail[a][b]):
                    checks.append(e)
                travel += raw.graph.edges[e][2]
                v = raw.graph.other(e,v)
            self.assertEqual((v,travel,tuple(checks)),(b,plan.length,plan.queries))
        return problem

    def test_public_inputs(self):
        net = graph(3,[(0,1,1,1),(1,2,1,1),(0,2,6,1)])
        index = Target(net,2,[0],scales=iter([2,5]))
        p = Problem(index,Source(net,0))
        self.assertEqual(p.evaluate(iter([0,1]),1),p.evaluate([0,1],1))
        self.assertEqual(set(index.guides),{2,5})
        for g in (0,True,2.0,F(1,2)):
            with self.assertRaises(ValueError):
                p.evaluate([0,1],g)
        for e in (False,0.0,-1,99):
            with self.assertRaises(ValueError):
                p.evaluate([e,1],2)

    def test_wide_compact_distances(self):
        net = graph(3,[(0,1,2**64,3),(1,2,2**63,1),(0,2,2**65,1)])
        p = self.compare(net,0,2,True)
        self.assertEqual(p.D,3*2**63)

    def test_bad_prefix(self):
        net = graph(5,[(0,1,1,1),(1,2,1,1),(2,4,1,1),(3,1,1,1),
                       (2,3,1,1),(3,4,6,1),(0,3,7,1)])
        p = self.compare(net,0,4,True)
        self.assertEqual(p.delta[1],10)
        self.assertGreater(p.fallbacks,0)

    def test_random_networks(self):
        rng = Random(3841)
        for i in range(180):
            n = rng.randint(3,8)
            edges = [(u,u+1,rng.randrange(1,20),rng.choice((1,3))) for u in range(n-1)]
            edges.extend((rng.randrange(n),rng.randrange(n),rng.randrange(1,70),rng.randrange(4))
                         for _ in range(6))
            self.compare(graph(n,edges),0,n-1,bool(i%2))

    def test_chain_prefix_not_reversible(self):
        edges = [(0,1,3,3),(1,2,2,1),(2,3,1,3),(3,4,4,3),
                 (0,5,4,3),(5,6,6,3),(6,4,6,3)]
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"input"
            with path.open("w") as f:
                print(7,len(edges),file=f)
                for u,v,w,flag in edges:
                    print(u,v,w,flag&1,flag>>1,file=f)
            r = load(path,{0:0,1:4})
        for i in range(2):
            self.compare(r.net,r.sites[i],r.sites[1-i],True,r,graph(7,edges))
