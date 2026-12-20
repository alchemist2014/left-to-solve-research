"""Compare budget choices with simple raw paths under individual deletions."""
from fractions import Fraction as F
from math import inf
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import unittest

from checks.deadline import graph, maps
from ctp.fast_deadline import Choice, Problem, Source, Target
from ctp.frontier import choices
from experiments.deadline_roads import load


def problem(net,s,t,roads=None):
    return Problem(Target(net,t,[s],roads=roads,scales=(2,9)),Source(net,s))


def raw_routes(net,s,t,g):
    """Enumerate witnesses using only physical segment deletion distances."""
    worlds = maps(net)
    cap = inf if g is None else g*worlds[None][s][t]
    routes = {}

    def visit(u,seen,path,paid,length):
        if u == t:
            routes[path] = (paid,length)
            return
        for v,w,e in net.out[u]:
            if v in seen or length+w > cap:
                continue
            start,tail = worlds[e][s][t],worlds[e][u][t]
            must_check = start != inf and (
                tail == inf or (g is not None and length+tail > g*start))
            queries = paid+(e,) if must_check else paid
            visit(v,seen|{v},path+(e,),queries,length+w)

    visit(s,{s},(),(),0)
    return routes


def scores(plans):
    return [(len(plan.queries),plan.length) for plan in plans]


class Frontier(unittest.TestCase):
    def compare(self,p,g,extra=None,raw=None):
        roads = p.index.roads
        if roads is None:
            paths = raw_routes(p.net,p.s,p.t,g)
        else:
            paths = raw_routes(raw,roads.vertices[p.s],roads.vertices[p.t],g)
        costs = {(len(paid),length) for paid,length in paths.values()}
        floor = min(costs)[0]
        expected = sorted((q,d) for q,d in costs
                          if (extra is None or q <= floor+extra)
                          and not any(a <= q and b <= d and (a,b) != (q,d)
                                      for a,b in costs))
        plans = choices(p,g,extra=extra)
        self.assertIsInstance(plans,tuple)
        self.assertEqual(scores(plans),expected)
        for plan in plans:
            self.assertIsInstance(plan,Choice)
            path = plan.path
            if roads is not None:
                u,expanded = p.s,[]
                for e in path:
                    expanded.extend(roads.expand(e,u))
                    u = p.net.graph.other(e,u)
                path = tuple(expanded)
            self.assertEqual(paths[path],(plan.queries,plan.length))
        return plans

    def test_nonconvex_curve_and_extra_above_nonzero_minimum(self):
        # Each one-way branch needs a check on every link after departure.
        # The middle point is above the chord joining the two endpoints.
        net = graph(8,[(0,2,10,1),(2,1,10,1),
                       (0,3,6,1),(3,4,6,1),(4,1,7,1),
                       (0,5,1,1),(5,6,2,1),(6,7,3,1),(7,1,4,1)])
        p = problem(net,0,1)
        curve = [(1,20),(2,19),(3,10)]
        for g in (2,None):
            for extra in (0,1,2,None):
                with self.subTest(g=g,extra=extra):
                    plans = self.compare(p,g,extra)
                    self.assertEqual(scores(plans),curve if extra is None else curve[:extra+1])
        self.assertEqual(scores(self.compare(p,F(19,10))),curve[1:])
        self.assertEqual(scores(self.compare(p,1)),curve[2:])

    def test_default_twenty_skips_a_gap_of_twenty_one(self):
        edges = [(i,i+1,1,1) for i in range(22)] + [(0,22,40,1)]
        p = problem(graph(23,edges),0,22)
        self.assertEqual(scores(choices(p)),[(0,40)])
        self.assertEqual(scores(self.compare(p,2,21)),[(0,40),(21,22)])
        self.assertEqual(scores(self.compare(p,None)),[(0,40),(21,22)])

    def test_exact_cap_and_integer_lengths_beyond_machine_words(self):
        unit = 2**67
        for offset in (0,1):
            direct = 21*unit+offset
            p = problem(graph(3,[(0,1,10*unit,1),(1,2,10*unit,1),
                                 (0,2,direct,1)]),0,2)
            expected = [(0,direct),(1,20*unit)]
            self.assertEqual(scores(self.compare(p,F(21,20))),expected[offset:])
            self.assertEqual(scores(self.compare(p,None)),expected)

    def test_mandatory_links_and_tied_routes(self):
        # Losing the initial or final segment makes the whole trip impossible.
        # Between them the direct route ties two paths needing more checks.
        net = graph(6,[(0,1,3,1),(1,2,1,1),(2,4,1,1),(1,3,1,1),
                       (3,4,1,1),(1,4,2,1),(4,5,1,1)])
        p = problem(net,0,5)
        for g in (1,2,None):
            self.assertEqual(scores(self.compare(p,g)),[(0,6)])

    def test_partial_reversal_inside_a_contracted_chain(self):
        edges = [(0,1,2,3),(1,2,2,1),(2,3,2,3),(3,4,4,3),(0,4,16,3)]
        raw = graph(5,edges)
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"raw.txt"
            with path.open("w") as f:
                print(5,len(edges),file=f)
                for u,v,w,mask in edges:
                    print(u,v,w,mask&1,mask>>1,file=f)
            roads = load(path,{0:0,4:4})
        p = problem(roads.net,roads.sites[0],roads.sites[4],roads)
        # Recovery at the second tail costs 2 + 2 + 16, exactly (5/4)*16.
        for g,queries in ((F(6,5),(1,2,3)),(F(5,4),(2,3))):
            plans = self.compare(p,g,raw=raw)
            self.assertEqual(plans[0].queries,queries)
        for g in (2,None):
            self.assertEqual(scores(self.compare(p,g,raw=raw)),[(0,16),(2,10)])
            self.assertEqual(scores(self.compare(p,g,1,raw)),[(0,16)])

    def test_mixed_directions_parallel_links_and_cycles(self):
        rng = Random(2741)
        for i in range(50):
            n = rng.randint(3,7)
            edges = [(u,u+1,rng.randint(1,10),rng.choice((1,3))) for u in range(n-1)]
            edges.extend((rng.randrange(n),rng.randrange(n),rng.randint(1,20),rng.randrange(4))
                         for _ in range(7))
            p = problem(graph(n,edges),0,n-1)
            for g in (1,F(3,2),2,None):
                with self.subTest(i=i,g=g):
                    self.compare(p,g)

    def test_invalid_parameters_including_on_zero_check_route(self):
        p = problem(graph(2,[(0,1,1,1)]),0,1)
        for g in (True,False,0,-1,F(9,10),2.0,"2"):
            with self.subTest(g=g), self.assertRaises(ValueError):
                choices(p,g)
        for extra in (True,False,-1,2.0,F(1,2),"1"):
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                choices(p,extra=extra)
