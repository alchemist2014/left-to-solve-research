"""Counterexample searches for the shared-report reduction from set cover."""
import unittest
from fractions import Fraction

from checks.shared_cover import graph, verify, minimal, distances, demand


class Cover(unittest.TestCase):
    def test_two_modes(self):
        sets=[{0,1},{1,2},{0,2}]
        for g in [Fraction(1),Fraction(6,5),Fraction(5,3),Fraction(2),Fraction(7,3),Fraction(11,4)]:
            data=graph(3,sets,g)
            n=len(data.sites)
            self.assertEqual(n,6 if g==1 else 4)
            self.assertEqual(verify(data),n*(n-1))
            if g>1:
                a=data.arm
                self.assertEqual(a%2,0)
                self.assertGreater(3*a+1,g*(a+1))
                self.assertLessEqual(a+3,g*(a+1))
                self.assertLessEqual(2*a+2,2*g*a)

    def test_insufficient_redundancy(self):
        with self.assertRaises(ValueError):
            graph(2,[{0},{1}],Fraction(2))
        with self.assertRaises(ValueError):
            graph(2,[{0,1},{0,1}],Fraction(3))

    def test_single_branch(self):
        data=graph(2,[{0},{1},{0,1}],Fraction(2))
        s,t=data.sites[0],data.sites[-1]
        d=distances(data,t)
        self.assertTrue(all(row[s]==3 for row in d))
        want=demand(data,s,t)
        self.assertEqual(minimal(data,s,t,d),want)
        self.assertEqual(len(want),2)
        self.assertEqual(demand(data,t,s),{frozenset()})
