"""Compare exact certificates with tiny physical decisions."""
from dataclasses import replace
from fractions import Fraction as F
import unittest

from ctp.parallel import Route, Trip, deterministic, randomized
from checks.parallel import Physical, check_randomized, check_plan, check_trip, tapes


class Oracle(unittest.TestCase):
    def test_reversible_cycles_and_trip_corruption(self):
        rows=[Route((1,500)),Route((501,))]
        g=Physical(rows,1)
        self.assertEqual(g.worlds,Physical(iter(rows),1).worlds)
        for fake in [Trip(-1,501,0,(),((-1,0,1),)),
                     Trip(1,1503,0,(),((1,0,1),(1,0,-1),(1,0,1))),
                     Trip(1,501,1,((-2,1),),((1,0,1),)),
                     Trip(1,501,0,(),((True,0,1),))]:
            with self.assertRaises(ValueError):
                check_trip(g,frozenset(),501,fake,3)
        self.assertEqual(g.solve(1)[0],0)

    def test_physical_worlds_and_observations(self):
        x=Route([1,2],[100,1],[False,False])
        self.assertEqual(len(Physical((x,x),4).worlds),7)
        g=Physical((x,x,x),2)
        self.assertEqual(len(g.worlds),22)
        self.assertEqual(g.solve(2)[0],2)
        self.assertEqual(Physical((x,x),1).solve(1)[0],1)
        y=Route([1,2],[9,1])
        self.assertEqual(Physical((y,y),1).solve(F(5,3))[0],0)
        self.assertEqual(Physical((y,y),1).solve(F(5,3)-F(1,100))[0],1)

    def test_posterior_still_requires_correctness_off_support(self):
        rows=(Route([1,2],[0,1]),Route([1,1,1],[9,3,3]),Route([1,1,1],[9,3,3]))
        g=Physical(rows,2)
        self.assertEqual(g.solve(1,{frozenset({(0,1)}):F(1)})[0],6)
        policy=randomized(rows,2)
        stats=check_randomized(g,policy)
        self.assertGreater(stats["leaves"],stats["worlds"])
        self.assertEqual(policy.value,6)
        with self.assertRaises(ValueError):
            check_randomized(g,replace(policy,value=F(23,4)))

    def test_closure_prices_and_shortest_actual_trip(self):
        a=Route([1]*4,[99,2,1,0])
        b=Route([1,3],[1,10])
        p=randomized((a,b),1)
        for world,cost in ((set(),3),({(0,0)},0),({(0,1),(0,2)},F(5,3)),
                           ({(0,1)},F(7,3)),({(0,2)},F(7,3)),({(0,3)},F(7,3))):
            plan=replace(p,k=2) if len(world)==2 else p
            result=list(tapes(plan,world))
            self.assertEqual(sum(w for _,w in result),1)
            self.assertEqual(sum(t.cost*w for t,w in result),cost)

    def test_reject_malformed_equilibrium_or_plan(self):
        rows=tuple(Route([1,1],[0,q]) for q in (1,2,2))
        g=Physical(rows,2)
        plan=deterministic(rows,2)
        check_plan(g,plan)
        with self.assertRaises(ValueError):
            check_plan(g,replace(plan,value=F(0)))
        search=randomized(rows,2)
        group=search.groups[0]
        check_randomized(g,search)
        for bad in (replace(group,cap=1),replace(group,types=((0,),(0,1))),
                    replace(group,law=replace(group.law,worlds=(((0,2),F(1)),))),
                    replace(group,law=replace(group.law,orders=(((0,1,1),F(1)),))),
                    replace(group,law=replace(group.law,value=group.law.value+F(1,10**30)))):
            with self.assertRaises(ValueError):
                check_randomized(g,replace(search,groups=(bad,)))
        with self.assertRaises(ValueError):
            check_randomized(g,replace(search,groups=()))

    def test_tied_unequal_and_every_step(self):
        fixtures=[([Route([1,1,1],[9,3,3]),Route([1,1,1],[9,1,1]),Route([4])],2),
                  ([Route([1,d-1],[9,q],[False,True])
                    for d,q in ((10,2),(12,1),(12,1),(13,1))],3)]
        for rows,k in fixtures:
            g=Physical(rows,k)
            check_randomized(g,randomized(rows,k))
            for factor in (1,F(6,5),F(3,2)):
                check_plan(g,deterministic(rows,k,factor))

    def test_exhaustive_panel_contract(self):
        from checks.parallel import panels, audit
        data=panels(True)
        self.assertEqual(len(data["two_link"]),3250)
        self.assertEqual(len(data["three_link"]),156)
        self.assertEqual(len(data["mixed"]),120)
        tiny=audit((data["two_link"][0],))
        self.assertEqual(tiny["records"]["cases"],12)
        self.assertEqual(tiny["randomized"]["games"],3)
