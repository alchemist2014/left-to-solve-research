"""Conditional price proofs for a single global split."""
import importlib.util
import itertools
import unittest

from experiments.shared.model import Map
from experiments.shared.columns import Program
from experiments.shared.split import conditioned, branch
from tests.test_shared_columns import FakePool


class Split(unittest.TestCase):
    def test_bad_branch(self):
        table = Map([(0,1)], [(0,0)], [1,1])
        proof = {"den":5,"claims":[]}
        for arc,k in ((-1,1),(1,1),(False,1),(0,True),(0,0),(0,3)):
            with self.subTest(arc=arc,k=k), self.assertRaises(ValueError):
                conditioned(table,0,proof,arc,k,False)
            with self.subTest(arc=arc,k=k), self.assertRaisesRegex(ValueError,"bad branch"):
                branch(None,table,0,{},arc,k,2,rounds=0)

    def test_conditioned(self):
        lengths=[1,4,2,1]
        table=Map([(0,1,2,3)], [(0,0),(0,1)], lengths)
        tolls=[(0,1,2),(0,3,9),(1,2,5)]
        proof={"den":4,"claims":[[83,84,15,tolls]]}
        for cap in (0,4,6,None):
            valid=[(i,j) for i in range(4) for j in range(i+1,5)
                   if j==i+1 or cap is None or sum(lengths[i:j])<=cap]
            for a,k,take in itertools.product((0,1),range(1,5),(True,False)):
                exact=-100
                for mask in range(1<<len(valid)):
                    seen={j for h,(x,y) in enumerate(valid)
                          if (mask>>h)&1 for j in range(x,y)}
                    def hit(A,K):
                        return set(range(K) if A else range(4-K,4))<=seen
                    if hit(a,k)==take:
                        rev=sum(w for A,K,w in tolls if hit(A,K))
                        exact=max(exact,rev-4*mask.bit_count())
                self.assertEqual(conditioned(table,cap,proof,a,k,take),15-exact)

    @unittest.skipUnless(importlib.util.find_spec("scipy"),"discovery uses scipy")
    def test_k4(self):
        table=Map([(k,) for k in range(4)], [(k,0) for k in range(4)], [1]*4)
        book={(a,b):[((a,1),),((b,1),)] for a,b in itertools.combinations(range(4),2)}
        class Local(FakePool):
            def extend(self,tasks,locked):
                return [[w,d,path,prices] for (s,t,_,prices),(w,d,path,_) in
                        zip(tasks,self.weigh(tasks))]
        self.assertAlmostEqual(Program(table,0,book).lp().value,2)
        tree=branch(Local(book),table,0,book,0,1,3,unit=0)
        self.assertEqual(tree[:3],["split",0,1])
        for j,proof in enumerate(tree[3:]):
            self.assertGreater(conditioned(table,0,proof,0,1,bool(j)),2*proof["den"])
            for s,t,w,tolls in proof["claims"]:
                self.assertEqual(w,Local(book).weigh([(s,t,0,tolls)])[0][0])
