"""Independent tiny plan and threshold checks."""
from dataclasses import replace
from fractions import Fraction as F
from unittest.mock import patch
import unittest

from ctp.graph import Graph
from ctp.layered import prepare, certificate
from checks.layered import check, walk, layouts, law_from_limits


class Oracle(unittest.TestCase):
    def test_coefficients_use_real_draw_masses(self):
        graph = Graph(4, [(0, 1, 6), (1, 2, 3), (2, 3, 1)])
        dag = prepare(graph, 0, 3)
        self.assertEqual(certificate(dag, 1, exact=True), 20)
        self.assertEqual(certificate(dag, 1), 10 * (1 + F(81, 80)))
        self.assertEqual(certificate(dag, 0), 10)
        self.assertEqual(certificate(dag, 8), 10 * (1 + F(81, 80) + F(159, 160)))
        for bad in (True, -1, 1.5):
            with self.assertRaises(ValueError):
                certificate(dag, bad)
        b, weights = law_from_limits([F(3, 5), F(9, 10)])
        self.assertEqual((b, tuple(weights)), (F(1, 2), (F(1, 3), F(2, 3))))

    def test_parallel_charge_in_scaled_units(self):
        graph = Graph(4, [(0, 1, 3), (1, 2, F(3, 2)), (1, 2, F(3, 2)), (2, 3, F(1, 2))])
        dag = prepare(graph, 0, 3)
        self.assertEqual(certificate(dag, 2, exact=True), 30)
        self.assertEqual(certificate(dag, 2), F(121, 4))
        self.assertEqual(certificate(dag, 1) / graph.scale, F(161, 16))

    def test_independent_walk_check(self):
        graph = Graph(4, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (1, 3, 2), (0, 2, 2)])
        dag = prepare(graph, 0, 3)
        closed = {2}
        log = [(e, e != 2) for e in [0, 1, 2, 1, 3]]
        self.assertEqual(walk(dag, closed, log, True), (5, 1, closed))
        for observed in (log[:-1], log + [(3, True)], [(0, 1)]+log[1:],
                         [(False, True)]+log[1:], log[:3]+[(4, True), (0, True), (3, True)],
                         log[:3]+log[2:], [(0, True), (0, True)]+log):
            with self.assertRaises(ValueError):
                walk(dag, closed, observed, True)

    def test_mutated_public_order_and_zero_trip(self):
        graph = Graph(3, [(0, 1, 3), (1, 2, 6), (0, 2, 9)])
        dag = prepare(graph, 0, 2)
        for bad in ((0, 2), (0, 2, 1), (1, 0, 2), (0, 1, 1, 2)):
            with patch("checks.layered.prepare", return_value=replace(dag, order=bad)):
                with self.assertRaises(ValueError):
                    check(graph, 0, 2, {0}, directed=False)
        for directed in (False, True):
            result, worst = check(graph, 1, 1, {0}, directed=directed)
            self.assertEqual(result["actions"], 0)
            self.assertEqual(result["promised"], 1)
            self.assertIsNone(worst)

    def test_full_path_intersection_and_sibling_finish(self):
        graph = Graph(6, [(0, 1, 5), (0, 2, 6), (1, 3, 2), (3, 4, 1),
                          (4, 5, 2), (3, 5, 3), (2, 4, 2)])
        result, witness = check(graph, 0, 5, {4}, directed=True)
        self.assertEqual(result["promised"], 1)
        self.assertEqual(result["thresholds"], 5)
        self.assertGreater(result["leaves"], result["thresholds"])
        self.assertGreater(witness[0], 0)
        no, witness = check(graph, 5, 0, {1, 2}, directed=False)
        self.assertEqual(no["exhausted"], 1)
        self.assertIsNone(witness)
        no, witness = check(graph, 5, 0, set(), directed=True)
        self.assertEqual(no["no_plan"], 1)
        self.assertIsNone(witness)

    def test_panel_totals(self):
        self.assertEqual(sum(1 for _ in layouts(3, (1, 2), True)), 125)
        self.assertEqual(sum(1 for _ in layouts(3, (1, 2), False)), 750)
