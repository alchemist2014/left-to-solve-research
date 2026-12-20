"""Exhaustive differential checks on post-allocation guarantees."""
from fractions import Fraction
from itertools import product
from math import comb
import random
import unittest

from experiments.staged.comparison import (envelope, exchanges, frontier, prices,
                                           restriction, release, contrast, invariant)
from experiments.staged.pool import optimize


class Transfer(unittest.TestCase):
    def test_random_panels(self):
        rng = random.Random(710974)
        for _ in range(120):
            direct, curves = [], []
            for _ in range(rng.randrange(1, 6)):
                d = rng.randint(3,20)
                n = rng.randint(1,min(4,d))
                direct.append(d)
                curves.append(list(zip(sorted(rng.sample(range(9),n)),
                                       sorted(rng.sample(range(d,2*d+1),n), reverse=True))))
            roof = max(Fraction(row[-1][1], d) for row,d in zip(curves,direct))
            x = [rng.choice(row)[0] for row in curves]
            old = prices(curves,x)
            paths = [(sum(q for q,v in p), [max(0,v-y) for (_,v),y in zip(p,old)])
                     for p in product(*curves)
                     if all(Fraction(v,d) <= roof for (_,v),d in zip(p,direct))]
            budget = rng.randint(min(q for q,_ in paths), sum(r[-1][0] for r in curves)+1)
            expected = []
            for delta in sorted({max(a) for _,a in paths} | {0}):
                feasible = [(q,sum(t>0 for t in a)) for q,a in paths if max(a)<=delta]
                bound = release(curves,direct,x,roof,delta,budget)
                self.assertEqual(bound['minimum_budget'], min(q for q,h in feasible))
                n = min((h for q,h in feasible if q<=budget), default=None)
                self.assertEqual(n,bound['changes'])
                if n is not None:
                    if not expected or expected[-1][1] > n:
                        expected.append([delta,n])
                    witness = bound['plan']
                    self.assertLessEqual(sum(witness),budget)
                    costs = prices(curves,witness)
                    self.assertEqual(sum(a>b for a,b in zip(costs,old)),n)
                    self.assertTrue(all(Fraction(w,d)<=roof and w<=v+delta
                                        for w,d,v in zip(costs,direct,old)))
            self.assertEqual(frontier(curves,direct,x,roof,budget), expected)
            limits = restriction(curves,direct,x,roof,expected[0][0])
            self.assertTrue(all(r for r in limits))

    def test_exchange(self):
        groups = [[(0,12),(1,10)]]*8
        x = optimize(groups,3)
        classes = exchanges(groups,x,comb(8,3))
        self.assertEqual(classes, [dict(ids=list(range(8)), low=[0]*8, higher=3, checks=1, saved=2)])
        self.assertEqual(envelope(groups,x['choices'],classes),[1]*8)
        self.assertTrue(invariant(groups,x['choices'],[1]*8,classes))
        self.assertFalse(invariant(groups,x['choices'],[1]*7+[0],classes))
        self.assertEqual(contrast(groups,x['choices'],[1]*8)['shorter'],5)
        with self.assertRaises(ValueError):
            exchanges(groups,x,54)

    def test_discrete(self):
        rows = [[(0,10),(2,9)],[(0,36),(2,25)],[(0,7),(2,6)]]
        d = [6,20,6]
        x = [0,2,0]
        self.assertEqual(frontier(rows,d,x,Fraction(5,3),2),[[0,0]])
        with self.assertRaises(ValueError):
            prices(rows,[1,2,0])
        with self.assertRaises(ValueError):
            frontier(rows,d,x,Fraction(5,4),2)
