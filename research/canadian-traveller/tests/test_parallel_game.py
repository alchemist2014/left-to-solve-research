"""Independent game payoffs, degenerate equilibria and constructive orders."""
from dataclasses import replace
from fractions import Fraction as F
from itertools import combinations, permutations
from random import Random
import unittest

from ctp.parallel_game import matrix, verify_matrix, type_game
from ctp.parallel_prefix import mix, prefix_bound


def loss(q,h,order,failed,cap):
    amount=0
    for i in order:
        if cap==0:
            break
        if i not in failed:
            return amount+q[i]
        cap-=1
        amount+=h[i]
    return amount


def full(q,h,cap):
    n=len(q)
    failed=[set(s) for count in range(min(n-1,cap)+1)
            for s in combinations(range(n),count)]
    return matrix([[loss(q,h,p,f,cap) for f in failed]
                   for p in permutations(range(n))]).value


class Matrix(unittest.TestCase):
    def test_exact_rectangles_and_degeneracy(self):
        for costs,expect in (([[0]],0),([[0,0,0],[0,0,0]],0),([[3],[0],[8]],0),
                             ([[7,2,6]],7),([[2,0],[0,1]],F(2,3)),
                             ([[0,2],[2,0],[1,1]],1),([[1,5],[4,1],[7,7]],F(19,7)),
                             ([[F(4,9),0,0],[0,1,1],[10,10,10]],F(4,13))):
            ans=matrix(costs)
            self.assertEqual(ans.value,expect,costs)
            verify_matrix(costs,ans)
            self.assertEqual(sum(ans.minimizer),1)
            self.assertEqual(sum(ans.maximizer),1)
        c=[[2,0],[0,1]]
        ans=matrix(c)
        self.assertEqual(ans.minimizer,(F(1,3),F(2,3)))
        self.assertEqual(ans.maximizer,ans.minimizer)
        for broken in (replace(ans,value=F(3)),replace(ans,minimizer=(F(1),F(0))),
                       replace(ans,maximizer=(F(1),F(0))),replace(ans,maximizer=(F(0),F(0))),
                       replace(ans,minimizer=(F(1),))):
            with self.assertRaises(ValueError):
                verify_matrix(c,broken)
        for bad in ([],[[]],[[1],[2,3]],[[True]],[[.5]],[[-1]]):
            with self.assertRaises(ValueError):
                matrix(bad)

    def test_type_strategy_against_entire_matrix(self):
        q,h=(1,2),(1,2)
        answer=type_game(q,h,(1,2),2)
        self.assertEqual(answer.value,F(13,5))
        self.assertEqual(dict(answer.worlds),{(0,2):F(1,5),(1,1):F(4,5)})
        self.assertEqual(sum(p for w,p in answer.orders if w[0]==0),F(1,5))
        for counts in ((1,2),(2,2),(1,1,1),(1,2,1),(3,1,1)):
            Q=(3,5,F(2,3))[:len(counts)]
            H=(F(5,2),3,F(7,12))[:len(counts)]
            expanded=[i for i,n in enumerate(counts) for _ in range(n)]
            for cap in range(0,sum(counts)+2):
                ans=type_game(Q,H,counts,cap)
                expected=full([Q[i] for i in expanded],[H[i] for i in expanded],cap)
                self.assertEqual(expected,ans.value,(counts,cap))
                self.assertEqual(sum(p for w,p in ans.orders),1)
                self.assertEqual(sum(p for w,p in ans.worlds),1)
                self.assertTrue(all(sorted(w)==expanded for w,p in ans.orders))

    def test_nonbinding_construction_all_subsets(self):
        rng=Random(88017)
        for n in range(1,10):
            for case in range(12):
                q=tuple(F(rng.randint(1,35),rng.randint(1,7)) for _ in range(n))
                h=tuple(x*F(rng.randint(3,6),6) for x in q)
                value,s=prefix_bound(q,h)
                ans=mix(q,h)
                self.assertEqual(ans.value,value)
                self.assertTrue(0<len(ans.orders)<=n)
                self.assertEqual(sum(p for w,p in ans.orders),1)
                self.assertEqual(sum(p for f,p in ans.worlds),1)
                labels=set(range(n))
                for w,p in ans.orders:
                    self.assertEqual(set(w),labels)
                    self.assertEqual(len(w),n)
                    self.assertGreater(p,0)
                scores=[]
                for i in labels:
                    score=sum(p*loss(q,h,w,labels-{i},n) for w,p in ans.orders)
                    scores.append(score)
                    if i in s:
                        self.assertEqual(score,value)
                self.assertEqual(max(scores),value)
                for r in range(1,n+1):
                    for a in combinations(range(n),r):
                        pairs=sum(h[i]*h[j] for i,j in combinations(a,2))
                        self.assertLessEqual(pairs+sum(q[i]*h[i] for i in a),
                                             value*sum(h[i] for i in a))
        self.assertEqual(dict(mix((2,1),(2,1)).orders),{(0,1):F(2,3),(1,0):F(1,3)})
        with self.assertRaises(ValueError):
            mix((0,1),(0,1))
