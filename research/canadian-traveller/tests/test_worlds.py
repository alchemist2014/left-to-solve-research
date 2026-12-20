"""Independent fixtures for the completion enumerator and the trip auditor."""
from fractions import Fraction
from math import inf
import unittest
from unittest.mock import patch

from checks.worlds import Atlas, Trial, collect, explain, subsets, sweep


ONE = (1, 0)
TWO = (1, 1)


def parallel():
    return Atlas(3, [(0,1,1), (0,2,6), (1,2,1), (1,2,2)], [ONE]*4)


class Oracle(unittest.TestCase):
    def test_subsets(self):
        self.assertEqual(sorted(subsets(0b101)), [0,1,4,5])
        self.assertEqual(list(subsets(0)), [0])

    def test_disjoint_extrema(self):
        graph = Atlas(5, [(0,1,1), (0,2,1), (0,3,1), (1,2,3),
                          (1,3,6), (2,4,1), (3,4,19)], [ONE]*7)
        result = graph.worst(0,4,1,1,31,0)
        self.assertEqual(result, (6,Fraction(5,2),3,0))
        self.assertEqual(explain(graph,0,4,1,1,31,0,(2,6)), (6,Fraction(13,10)))
        self.assertEqual(explain(graph,0,4,1,1,31,0,(1,5)), (3,Fraction(5,2)))

    def test_stranding_and_empty_world(self):
        graph = parallel()
        self.assertEqual(graph.worst(0,2,1,1,3,0), (inf,inf,4,1))
        self.assertEqual(graph.worst(0,2,1,1,1,2), (0,1,3,0))
        with self.assertRaises(ValueError):
            graph.worst(0,2,1,1,1,14)
        with self.assertRaises(ValueError):
            graph.worst(0,2,1,1,3,2)
        with self.assertRaises(ValueError):
            graph.worst(0,2,1,0,3,0)

    def test_path_violations(self):
        graph = parallel()
        for path in ((0,), (0,3), (2,), (0,0,1), (0,-1), (0,False), (0,5), ()):
            with self.subTest(path=path), self.assertRaises(AssertionError):
                explain(graph,0,2,1,1,3,8,path)
        graph = Atlas(3, [(0,1,1),(0,2,2)], [TWO,ONE])
        with self.assertRaises(AssertionError):
            explain(graph,0,2,1,1,3,0,(0,0,1))

    def test_shared_status_and_exact_units(self):
        graph = Atlas(3, [(1,0,Fraction(1,3)), (2,0,Fraction(5,6)),
                          (1,2,Fraction(1,4))], [TWO,(0,1),ONE])
        self.assertEqual(graph.scale, 12)
        self.assertEqual(graph.worst(0,2,1,4,3,0), (8,Fraction(9,5),2,0))
        self.assertEqual(graph.dist[2][0][1], inf)
        self.assertEqual(graph.dist[2][1][0], inf)
        self.assertEqual(graph.dist[3][1][2], 14)
        self.assertEqual(graph.dist[3][2][0], inf)

    def test_nonshortest_committed_approach(self):
        graph = Atlas(4, [(0,1,1),(1,2,3),(0,2,1),(2,3,2)], [ONE]*4)
        self.assertEqual(graph.worst(0,3,2,4,7,0), (3,2,1,0))

    def test_reject_invalid_enumerations(self):
        for mask in (-1,True):
            with self.assertRaises(ValueError):
                list(subsets(mask))
        with self.assertRaises(ValueError):
            Atlas(2,[(0,1,1)],[])
        with self.assertRaises(ValueError):
            Atlas(2,[(0,1,0)],[ONE])
        with self.assertRaises(ValueError):
            parallel().worst(0,0,1,1,3,0)
        with self.assertRaises(ValueError):
            collect(0)


class Chronology(unittest.TestCase):
    def test_unread_free_information(self):
        graph = Atlas(4,[(0,1,1),(1,2,1),(2,3,1),(1,3,3)],[ONE]*4)
        trial = Trial(graph,0,3,15,"arrival",None)
        trial.local()
        trial.check(1)
        trial.check(2)
        trial.step(0)
        with self.assertRaisesRegex(AssertionError,"disclosure"):
            trial.step(1)
        with self.assertRaisesRegex(AssertionError,"disclosure"):
            trial.check(3)
        trial.local()
        trial.step(1)
        trial.local()
        with self.assertRaisesRegex(AssertionError,"remote"):
            trial.check(3)
        trial.step(2)
        trial.finish(3)

    def test_unsafe_before_arrival_disclosure(self):
        # The true input is clear but the two hidden exits may both be closed.
        for objective,limit in (("arrival",None),("excess",100),("ratio",100)):
            with self.subTest(objective=objective):
                x = Trial(parallel(),0,2,15,objective,limit)
                x.local()
                with self.assertRaisesRegex(AssertionError,"completion"):
                    x.step(0)

    def test_query_order_and_redundancy(self):
        x = Trial(parallel(),0,2,11,"arrival",None)
        self.assertFalse(x.local())
        self.assertFalse(x.check(2))
        for e in (2,0,-1,4,True):
            with self.assertRaises(AssertionError):
                x.check(e)
        self.assertTrue(x.check(3))
        x.step(0)
        self.assertEqual(x.local(), {2})
        for e in (2,0):
            with self.assertRaises(AssertionError):
                x.step(e)
        x.step(3)
        with self.assertRaises(AssertionError):
            x.finish(99)
        x.finish(3)
        self.assertEqual(x.queries, [(0,0,2),(0,0,3)])

    def test_return_charge_visible_before_any_step(self):
        graph = Atlas(3, [(0,1,1),(0,2,3),(1,2,1)], [TWO,ONE,ONE])
        for obj,lim in (("excess",1),("ratio",Fraction(8,5))):
            x = Trial(graph,0,2,7,obj,lim)
            x.local()
            with self.assertRaisesRegex(AssertionError,"completion"):
                x.step(0)
        for obj,lim in (("excess",2),("ratio",Fraction(5,3))):
            x = Trial(graph,0,2,3,obj,lim)
            for e in (0,0,1):
                x.local()
                x.step(e)
            x.finish(5)

    def test_incoming_disclosure_and_reversed_move(self):
        graph = Atlas(3, [(0,1,1),(0,2,4),(2,1,2)], [(0,1),ONE,ONE])
        x = Trial(graph,0,2,7,"arrival",None)
        x.local()
        with self.assertRaises(AssertionError):
            x.check(0)
        with self.assertRaises(AssertionError):
            x.step(0)
        with self.assertRaises(AssertionError):
            x.finish(0)

    def test_live_small_sweep(self):
        counters = sweep(3, [(0,1,1),(0,2,6),(1,2,1),(1,2,2)], [ONE]*4)
        self.assertEqual(counters["physical_worlds"], 16)
        self.assertEqual(counters["disclosures"], 81)
        self.assertEqual(counters["evaluations"], 3*counters["prefixes"])
        self.assertGreater(counters["unsafe"], 0)
        self.assertGreater(counters["queries"], 0)
        self.assertGreater(counters["online_world_checks"], counters["journeys"])

    def test_serial_family_counts(self):
        slots = {"line":(2,((0,1),))}
        with patch("checks.worlds.SLOTS",slots), patch("checks.worlds.FIXED",{}):
            report = collect(1)
        line = report["families"]["line"]
        self.assertEqual(line,report["total"])
        self.assertEqual(line["graphs"],4)
        self.assertEqual(line["physical_worlds"],7)
        self.assertEqual(line["disclosures"],10)
        self.assertEqual(line["feasible_world_pairs"],4)
        self.assertEqual(line["feasible_disclosure_pairs"],8)
        self.assertEqual(line["prefixes"],12)
        self.assertEqual(line["journeys"],4*len(report["runs"]))
