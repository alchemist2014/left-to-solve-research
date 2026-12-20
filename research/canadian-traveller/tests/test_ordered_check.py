"""Independent calculations for the finite interval verifier."""
from collections import Counter
from fractions import Fraction as F
import unittest

from tests.test_chain import fixture
from tests.test_ordered import LATE, AGAIN, STRICT, SKIP
from checks.exhaustive import distances
from checks.ordered import (profiles, word, floors, interval, upper, phase, prices,
                            restart_cost, verify, bounds, tree_cost, rate)


class Intervals(unittest.TestCase):
    def test_threshold_floors(self):
        self.assertEqual(floors(F(1000),4),
            (1000,750,250,833,166,83,666,-417,1166,-917,1666,-1417))
        for i in range(5):
            self.assertEqual(floors(1000+F(i,64),4),floors(F(1000),4))
        self.assertNotEqual(floors(F(1000),1),floors(F(1999999,2000),1))

    def test_dynamic_mixing(self):
        values=[[4194304,4194172,4194041,4193910,4193779],
                [4068474,4068345,4068216,4068087,4067958],
                [3296722,3296605,3296488,3296371,3296254]]
        for w,answer in zip((1000,985,893),values):
            self.assertEqual([rate(w,1000+F(j,64)) for j in range(5)],answer)
        size=1<<22
        a=interval(985,F(1000),F(16001,16))
        b=interval(1000,F(1000),F(16001,16))
        expected=F(4068474,size)*(1+F(525,size))
        self.assertEqual(upper(*a,upper(*b,1,2),0),expected)
        self.assertEqual(upper(*b,2,1),2)
        for i in range(5):
            self.assertLess(F(values[1][i],size)*(2-F(values[0][i],size)),expected)

    def test_grouping(self):
        for d,opt in ((1,1),(3,4),(10,11),(10,17),(7,50),(1,1000)):
            direct=[word(d,opt,3,7,i) for i in range(128)]
            runs=profiles(d,opt,3,7)
            reached=[]
            for start,end in runs:
                self.assertLessEqual(start,end)
                for i in range(start,end+1):
                    self.assertEqual(direct[i],direct[start])
                    reached.append(i)
                if end<127:
                    self.assertNotEqual(direct[end],direct[end+1])
            self.assertEqual(reached,list(range(128)))
        with self.assertRaises(ValueError):
            profiles(0,1,2,7)
        with self.assertRaises(ValueError):
            profiles(2,1,2,7)

    def test_exact_weight_and_upper_bound(self):
        g,s,t,f=fixture(LATE)
        opt=distances(g.n,g.edges,f)[0][s][t]
        delta=prices(g,s,t,f,opt)
        outputs=[]
        for i in range(5):
            cap=1000+F(i,64)
            tree=phase(g,s,t,f,opt,None,frozenset(),cap,cap,delta,Counter())
            value=tree_cost(tree)
            p=F(rate(985,cap),1<<22)
            a=F(699051,1<<20)
            self.assertEqual(value,p*(a*3919+(1-a)*2965)+(1-p)*3919)
            outputs.append(value)
        bracket=phase(g,s,t,f,opt,None,frozenset(),F(1000),F(16001,16),delta,Counter())
        self.assertEqual(tree_cost(bracket),max(outputs))

    def test_forced_branch_appears_at_interior_price(self):
        # The second gate has zero gap only at the left endpoint.
        g,s,t,f=fixture(SKIP.replace("sg750","sg899"))
        opt=distances(g.n,g.edges,f)[0][s][t]
        delta=prices(g,s,t,f,opt)
        lo,hi=F(1000),F(16001,16)
        stats=Counter()
        bracket=phase(g,s,t,f,opt,None,frozenset(),lo,hi,delta,stats)
        self.assertEqual(stats["walks"],9)
        bound=tree_cost(bracket)
        for i in range(65):
            cap=lo+F(i,1024)
            actual=Counter()
            tree=phase(g,s,t,f,opt,None,frozenset(),cap,cap,delta,actual)
            self.assertEqual(actual["walks"],8 if i==0 else 9)
            self.assertLessEqual(tree_cost(tree),bound)

    def test_cross_cap(self):
        for spec in ("sa8 at1* sb9 bt1* sc9 ct1","sa1 at1* st1000",
                     "sa1 at1* st3 bb1*","sa9 at1* sb9 bt1"):
            g,s,t,f=fixture(spec)
            d=distances(g.n,g.edges,())[0][s][t]
            opt=distances(g.n,g.edges,f)[0][s][t]
            for k in (None,len(f),len(f)+1):
                total,stats=verify(g,s,t,f,d,opt,k)
                self.assertGreaterEqual(total,opt)
                self.assertLessEqual(total, bounds(len(f),k)*opt)
                self.assertEqual(stats["grid_indices"],1<<20)
            if spec.startswith("sa8"):
                self.assertEqual(restart_cost(g,s,t,f,2,Counter()),35)

    def test_complete_branches(self):
        for spec,order in ((STRICT,"syt"),(SKIP,"st"),(AGAIN,"st")):
            g,s,t,f=fixture(spec,order)
            opt=distances(g.n,g.edges,f)[0][s][t]
            stats=Counter()
            tree=phase(g,s,t,f,opt,None,frozenset(),F(1000),F(1000),
                       prices(g,s,t,f,opt),stats)
            self.assertGreaterEqual(stats["walks"],3)
            self.assertGreaterEqual(tree_cost(tree),opt)
            if spec==STRICT:
                self.assertGreater(stats["blocked_prefix-4"],0)
            if spec==AGAIN:
                self.assertEqual(stats["walks"],5)
                self.assertGreater(stats["chain_3"],0)
