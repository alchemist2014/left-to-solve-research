"""Checks for the independent path interpreter with copied boundary tails."""
from fractions import Fraction as F
from unittest import TestCase
from unittest.mock import patch
from dataclasses import replace

from ctp.graph import Graph
from ctp.layered import prepare
from ctp.corridor import corridor_thresholds
from checks.corridor import check, mesh_optimum, profile


class CorridorChecker(TestCase):
    def test_forced_tail_and_parallel_arms(self):
        graph = Graph(5, [(0, 1, 1), (1, 2, 2), (2, 3, 2), (3, 4, 1),
                          (1, 2, 2), (3, 4, 1)])
        dag = prepare(graph, 0, 4)
        attrs = profile(dag)
        self.assertEqual(attrs[0], (0, 1))
        self.assertEqual(attrs[1], (1, 5))
        self.assertEqual(attrs[2], (3, 5))
        self.assertEqual(attrs[4], (1, 5))
        self.assertEqual(attrs[5], (5, 6))
        self.assertEqual(mesh_optimum(attrs, 6, 2), F(5, 12))
        info, witness = check(graph, 0, 4, {3}, True)
        self.assertGreater(info["leaves"], info["thresholds"])
        self.assertEqual(info["promised"], 1)
        self.assertIsNotNone(witness)

    def test_brute_force_rejects_bad_table(self):
        graph = Graph(4, [(0, 1, 1), (1, 2, 3), (2, 3, 2), (2, 3, 2)])
        law = corridor_thresholds(prepare(graph, 0, 3))
        with patch("checks.corridor.corridor_thresholds", return_value=replace(law, cap=F(0))):
            with self.assertRaises(ValueError):
                check(graph, 0, 3, {3}, False)

    def test_parallel_may_split_more_often_than_vertex_count(self):
        for n in (1, 2, 5, 7):
            graph = Graph(2, [(0, 1, 1)] * n)
            info, witness = check(graph, 0, 1, set(range(n)), True)
            self.assertIsNone(witness)
            self.assertEqual(info["exhausted"], 1)
            self.assertEqual(info["leaves"], 1 << n)
