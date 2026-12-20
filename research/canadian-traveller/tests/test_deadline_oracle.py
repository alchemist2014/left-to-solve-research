"""Test the adaptive information oracle without using the path-price formula."""
import unittest
from fractions import Fraction

from checks.deadline import Atlas, graph


class Oracle(unittest.TestCase):
    def test_early_check_or_long_route(self):
        net = graph(3,[(0,1,1,1),(1,2,1,1),(0,2,6,1)])
        a = Atlas(net,0,2)
        self.assertEqual(a.best_ratio(0),3)
        self.assertEqual(a.best_ratio(1),1)
        self.assertEqual(a.best_ratio(0,extra=1),Fraction(5,2))
        self.assertEqual(a.best(2,0,(2,9,3)),(9,2))
        self.assertEqual(a.best(3,0,(2,9,3)),(0,6))
        self.assertEqual(a.best(1,4,(2,9,3)),(0,6))

    def test_any_arrival_needs_information(self):
        a = Atlas(graph(4,[(0,1,1,1),(0,2,1,1),(1,3,1,1),(2,3,4,1)]),0,3)
        self.assertIsNone(a.best_ratio(0))
        self.assertEqual(a.best_ratio(1),1)
        self.assertEqual(a.best(2,0,(5,5,6,2)),(6,2))
        self.assertEqual(a.best(Fraction(5,2),0,(5,5,6,2)),(2,5))

    def test_return_to_source_or_pay(self):
        a = Atlas(graph(4,[(0,1,99,3),(0,2,99,3),(1,3,1,3),(2,3,1,3)]),0,3)
        self.assertEqual(a.best_ratio(0),Fraction(298,100))
        self.assertEqual(a.best_ratio(1),1)
        self.assertEqual(a.best(2,0,(1,1,4,9)),(4,100))
        self.assertEqual(a.best(3,0,(1,1,4,9)),(0,100))
