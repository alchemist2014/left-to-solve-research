"""Check the reporting model with direct raw deletions and subset cover."""
from functools import lru_cache
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import unittest

from checks.deadline import graph
from ctp.frontier import choices
from ctp.intervals import Reports, IntervalIndex, IntervalProblem, cover_prices, groups
from experiments.deadline_roads import load
from tests.test_budget_frontier import problem, raw_routes, scores


def exact_cost(weights,cap,start):
    """Any subset union of offered intervals, including extra positions."""
    masks=set()
    n=len(weights)
    for i in range(n):
        for j in range(i+1,n+1):
            if j==i+1 or cap is None or sum(weights[i:j])<=cap:
                masks.add((1<<j)-(1<<i))

    @lru_cache(None)
    def price(left):
        if left==0:
            return 0
        return 1+min(price(left & ~x) for x in masks if left & x)
    return price((1<<n)-(1<<start))


def fixture(edges,s,t,*,extra=()):
    n=1+max(max(u,v) for u,v,_,_ in edges)
    with TemporaryDirectory() as tmp:
        path=Path(tmp)/"segments"
        with path.open("w") as stream:
            print(n,len(edges),file=stream)
            for u,v,w,mask in edges:
                print(u,v,w,mask&1,mask>>1,file=stream)
        roads=load(path,{v:v for v in (s,t,*extra)})
    raw=graph(n,edges)
    p=problem(roads.net,roads.sites[s],roads.sites[t],roads)
    return p,raw,tuple(w for u,v,w,mask in edges)


def row(weights,flags,alt):
    return [(i,i+1,w,f) for i,(w,f) in enumerate(zip(weights,flags,strict=True))]+[
        (0,len(weights),alt,3)]


def view(fix,cap):
    p,_,cm=fix
    reports=Reports(p.index.roads,cm,cap)
    return IntervalProblem(p,IntervalIndex(p.index,reports))


MIXED=row([2,2,2,4],[3,1,3,3],16)


class Intervals(unittest.TestCase):
    def test_minimums_against_every_subset(self):
        for n in range(1,6):
            for weights in product((1,2,3),repeat=n):
                for cap in (1,2,3,4,5,6,None):
                    counts=cover_prices(weights,cap)
                    for start in range(n+1):
                        exact=exact_cost(weights,cap,start)
                        self.assertEqual(counts[n-start],exact)
                        selection=tuple(groups(tuple(range(start,n)),weights,cap))
                        self.assertEqual(len(selection),exact)
                        self.assertEqual(tuple(j for r in selection for j in r),
                                         tuple(range(start,n)))
        self.assertEqual(tuple(groups((0,1,2),(7,1,1),6)),((0,),(1,2)))
        self.assertEqual(tuple(groups((0,1,2),(2,2,2),4)),((0,1),(2,)))
        self.assertEqual(tuple(groups((2,1,0),(2,2,2),4)),((2,1),(0,)))

    def test_reversal_permission_and_boundary(self):
        forward=fixture(MIXED,0,4)
        back=fixture(row([4,2,2,2],[3,3,2,3],16),4,0)
        for fix,ids in ((forward,(2,3)),(back,(1,0))):
            for cap in (1,5,6,7,None):
                p=view(fix,cap)
                ans=choices(p,2)
                paid=tuple((i,) for i in ids) if cap and cap<6 else (ids,)
                self.assertEqual(scores(ans),[(0,16),(len(paid),10)])
                self.assertEqual(ans[1].queries,paid)
                self.assertEqual(choices(p,None),ans)
                self.assertEqual(choices(p,2,extra=0),ans[:1])

    def test_threshold_equality_and_mandatory_prefix(self):
        for alt,q in ((10,1),(9,2)):
            ans=choices(view(fixture(row([5,1,2],[3]*3,alt),0,3),2))
            self.assertEqual(scores(ans),[(0,alt),(q,8)])
        head=[(0,1,2,1),(1,2,3,1),(2,3,1,1)]
        fix=fixture(head+[(u+3,v+3,w,f) for u,v,w,f in MIXED],0,7)
        p=view(fix,6)
        self.assertEqual((p.mandatory,fix[0].mandatory),(1,3))
        self.assertEqual(scores(choices(p,2)),[(0,22),(1,16)])
        self.assertEqual(choices(p,2)[1].queries,((5,6),))

    def test_splits_at_retained_vertex(self):
        edges=row([1]*4,[1]*4,7)
        a=choices(view(fixture(edges,0,4),4))
        b=choices(view(fixture(edges,0,4,extra=[2]),4))
        self.assertEqual(a[-1].queries,((1,2,3),))
        self.assertEqual(b[-1].queries,((1,),(2,3)))

    def test_nonconvex_frontier_and_large_costs(self):
        edges=[(0,2,10,1),(2,1,10,1),(0,3,6,1),(3,4,6,1),(4,1,7,1),
               (0,5,1,1),(5,6,2,1),(6,7,3,1),(7,1,4,1)]
        fix=fixture(edges,0,1)
        for cap,expected in ((4,[(1,20),(2,19),(3,10)]),
                             (6,[(1,20),(2,10)]),(9,[(1,10)])):
            self.assertEqual(scores(choices(view(fix,cap))),expected)
        self.assertEqual(scores(choices(view(fix,4),extra=1)),[(1,20),(2,19)])
        long=fixture(row([1]*421,[1]*421,800),0,421)
        self.assertEqual(scores(choices(view(long,1),extra=None)),[(0,800),(420,421)])
        self.assertEqual(scores(choices(view(long,20))),[(0,800)])
        self.assertEqual(scores(choices(view(long,21))),[(0,800),(20,421)])

    def test_bad_limits_layout_and_witnesses(self):
        fix=fixture(MIXED,0,4)
        p,_,cm=fix
        for cap in (-1,True,0,1.25):
            with self.assertRaises(ValueError):
                view(fix,cap)
        for lengths in (cm[:-1],(2,2,2,3,16), (0,4,2,4,16)):
            with self.assertRaises(ValueError):
                Reports(p.index.roads,lengths,5)
        other=view(fixture(MIXED,0,4),6)
        with self.assertRaises(ValueError):
            IntervalProblem(p,other.index)
        with self.assertRaises(ValueError):
            IntervalIndex(p.index,other.index.reports)
        v=view(fix,None)
        for g in (0,1.1,True):
            with self.assertRaises(ValueError):
                choices(v,g)
        with self.assertRaises(ValueError):
            v.evaluate([],2)

    def test_direct_raw_deletions_and_exhaustive_paths(self):
        rng=Random(79371)
        for i in range(65):
            n=rng.randint(4,9)
            edges=[(u,u+1,rng.randint(1,9),rng.choice((1,3))) for u in range(n-1)]
            edges.append((0,n-1,rng.randint(8,36),3))
            edges.extend((rng.randrange(n),rng.randrange(n),rng.randint(1,20),rng.randrange(4))
                         for _ in range(i%5))
            fix=fixture(edges,0,n-1)
            p,raw,cm=fix
            roads=p.index.roads
            cuts=set(roads.vertices)
            for g in (1,Fraction(3,2),2,None):
                paths=raw_routes(raw,0,n-1,g)
                for cap in (1,6,15,None):
                    costs=set()
                    for route,(paid,length) in paths.items():
                        u=0
                        block=[]
                        q=0
                        for e in route:
                            block.append(e)
                            u=raw.graph.other(e,u)
                            if u in cuts:
                                late=[a for a in block if a in paid]
                                if late:
                                    self.assertEqual(late,block[-len(late):])
                                    q+=exact_cost([cm[j] for j in block],cap,
                                                  len(block)-len(late))
                                block=[]
                        costs.add((q,length))
                    expected=sorted((q,w) for q,w in costs
                                    if not any(a<=q and b<=w and (a,b)!=(q,w)
                                               for a,b in costs))
                    plans=choices(view(fix,cap),g,extra=None)
                    self.assertEqual(scores(plans),expected,(edges,g,cap))
                    for plan in plans:
                        u=p.s
                        route=[]
                        for e in plan.path:
                            route.extend(roads.expand(e,u))
                            u=roads.net.graph.other(e,u)
                        checked=tuple(j for group in plan.queries for j in group)
                        self.assertEqual((checked,plan.length),paths[tuple(route)])
                        for group in plan.queries:
                            if len(group)>1 and cap is not None:
                                self.assertLessEqual(sum(cm[j] for j in group),cap)
