"""Absolute distance guarantees with paid observations on disjoint routes."""
from fractions import Fraction as F
from random import Random
import unittest

from ctp.parallel import Route, deterministic, randomized, replay


def one_way(d,q):
    return Route((1,d-1),(9,q),(False,True))


class Parallel(unittest.TestCase):
    def test_exact_data(self):
        r=Route([1,2,F(3,2),1],[14,1,1,4],[True,False,True,True])
        self.assertEqual((r.m,r.b,r.length,r.full,r.hit),(4,1,F(11,2),6,F(9,2)))
        self.assertEqual(r.prefix,(0,1,3,F(9,2),F(11,2)))
        self.assertEqual(r.fees,(6,5,4,0))
        self.assertEqual(Route([1,2,2],[0,3,3]).hit,r.hit)
        for bad in (tuple(),((),),((0,),),((3.5,),),((True,),),((1,),(-1,)),
                    ((1,),(.5,)),((1,),()),((1,),(1,),(1,))):
            with self.assertRaises((ValueError,TypeError)):
                Route(*bad)
        for rows,k,g in (([],0,1),([r],-1,1),([r],True,1),([r],2,1.1),
                         ([r],0,0),([r],0,F(3,4)),([[]],1,2)):
            with self.assertRaises(ValueError):
                deterministic(rows,k,g)
        p=deterministic([r],30,1)
        self.assertEqual(p.value,0)
        with self.assertRaises(ValueError):
            replay(p,{(0,0)})
        with self.assertRaises(ValueError):
            replay(p,{(0,4)})

    def test_long_route_and_duplicate_index_validation(self):
        policy=deterministic([Route((1,1))]*2,1)
        for pair in ((False,False),(0,0.0),(F(0),0)):
            with self.assertRaises(ValueError):
                replay(policy,[(0,0),pair])
        p=deterministic([Route((1,)*1005),Route((2,)),Route((3,))],2,2)
        self.assertEqual(p.value,0)
        self.assertEqual(replay(p,{(1,0),(2,0)}).distance,1005)

    def test_budget_and_return_thresholds(self):
        rows=[Route([1]*5)]*3
        for allowed in range(5,24):
            policy=deterministic(rows,2,F(allowed,5))
            self.assertEqual(policy.value,max(0,8-(allowed-5)//2))
            for bad in (set(),{(0,0),(1,4)},{(1,3),(2,4)},{(0,4),(0,1)}):
                trip=replay(policy,bad)
                self.assertLessEqual(trip.distance,allowed)
                self.assertLessEqual(trip.cost,policy.value)
                self.assertTrue(all(i!=trip.route for i,j in bad))
        self.assertEqual(deterministic([one_way(5,3)]*3,20,30).value,6)
        # Exploring the first centimetre saves seven at exactly the threshold.
        unequal=[Route([1,1],[7,7]),one_way(3,9)]
        self.assertEqual(deterministic(unequal,1,F(5,3)).value,0)
        self.assertEqual(deterministic(unequal,1,F(5,3)-F(1,10000)).value,7)

    def test_need_for_adaptation(self):
        rows=[one_way(d,q) for d,q in [(10,2),(12,1),(12,1),(13,1)]]
        solution=deterministic(rows,3,F(6,5))
        self.assertEqual(solution.value,3)
        self.assertEqual(replay(solution,set()).queries,((3,1),(0,1)))
        self.assertEqual(replay(solution,{(0,1)}).route,3)
        self.assertEqual(replay(solution,{(3,1),(1,1),(2,1)}).route,0)
        self.assertEqual(deterministic(rows,3,1).value,4)
        with self.assertRaises(ValueError):
            replay(solution,{(3,1),(1,1),(2,1),(2,0)})

    def test_unequal_rows_and_free_checks(self):
        cases=[([one_way(3,2),one_way(4,8),one_way(5,1)],2,10),
               ([one_way(3,0),one_way(4,8),one_way(5,1)],1,0),
               ([one_way(3,1),one_way(3,2),one_way(3,2)],2,F(13,5)),
               ([Route([3])]*3,8,0),
               ([Route([1,2]),Route([1,2])],0,0),
               ([Route([1]*10)]*10,9,F(153,5))]
        rng=Random(35)
        for rows,k,value in cases:
            policy=randomized(rows,k)
            self.assertEqual(policy.value,value)
            for sample in range(30):
                choices=[(i,j) for i,r in enumerate(rows[:-1]) for j in range(r.m)]
                failed=set(rng.sample(choices,k=rng.randint(0,min(k,len(choices)))))
                result=replay(policy,failed,rng)
                self.assertEqual(result.distance,
                    min(r.length for i,r in enumerate(rows) if all(a!=i for a,_ in failed)))
                self.assertEqual(len(set(result.queries)),len(result.queries))
                self.assertTrue(all(j>0 for i,j in result.queries))

    def test_pressure_on_record_position_and_budget(self):
        rows=[Route((2,n)) for n in (8,9,9)]
        self.assertEqual(deterministic(rows,2,F(6,5)).value,2)
        rows=[one_way(d,q) for d,q in [(10,2),(12,1),(12,1),(13,1)]]
        self.assertEqual(deterministic(rows,3,F(6,5)-F(1,1000)).value,4)

    def test_nonbinding_prefix_and_binding_single_failure(self):
        a=Route([1,1,1],[9,3,3])
        b=Route([1,1,1],[9,1,1])
        c=Route([1,2],[9,F(1,20)])
        self.assertEqual(randomized([a,b,Route([4])],2).value,F(49,8))
        game=randomized([a,b,c,c,Route([4])],4)
        self.assertEqual(game.value,F(49,8))
        self.assertLessEqual(len(game.groups[0].law.orders),4)
        self.assertEqual(randomized([one_way(3,1),a,a],2).value,6)

    def test_equal_cost_ties(self):
        rows=[Route([1]*4,[0,1,1,4]),Route([1,1,2],[0,3,3]),Route([1,3],[0,6])]
        self.assertEqual(randomized(rows[:2],1).value,6)
        self.assertEqual(deterministic(rows,2,1).value,12)
        self.assertEqual(deterministic([Route((1,)*10)]*10,9,1).value,81)
