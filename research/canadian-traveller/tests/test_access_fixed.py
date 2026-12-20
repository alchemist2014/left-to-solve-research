"""Check a common fixed list for all ordered pairs, including free origin observations."""
import unittest

from experiments.access.model import affected, marks, reports
from tests.test_access_oracle import Physical, chains, intervals, tiny_panels


class Fixed(unittest.TestCase):
    def test_combine_labels_by_trip(self):
        a = {10: 1, 11: 2}
        b = {(10, 11): 4, (10, 50): 2, (11, 50): 1}
        self.assertEqual(affected(a, b), {10: 7, 11: 7, 50: 3})
        self.assertEqual(a, {10: 1, 11: 2})
        self.assertEqual(affected({}, {}), {})
        for invalid in ((None, {}), ({}, None), ({}, {0: 1}), ({}, {(0, 1, 2): 1})):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                affected(*invalid)

    def test_one_segment_observed_at_both_ends(self):
        roads = [(0, 1, [(87, 26000, 3)])]
        sites = {101: 0, 37: 1}
        central = marks(roads, sites, {0: 3}, {})
        local = marks(roads, sites, {0: 3}, {}, local=True)
        self.assertEqual(central, {0: {0}})
        self.assertFalse(local.get(0))
        self.assertEqual(list(reports(roads, central, 25000)), [(0, 0, 1)])
        self.assertEqual(list(reports(roads, local, 25000)), [])

    def test_one_endpoint_free_for_each_direction(self):
        # Stored in the same orientation. Only the first chain goes from 0 to 1.
        roads = chains((0, 1, 1, 3, 3), (0, 1, 3, 3, 2))
        sites = {101: 0, 37: 1}
        local = marks(roads, sites, {0: 2, 1: 1}, {}, local=True)
        self.assertEqual(local, {0: {1, 2}, 1: {0, 1}})
        self.assertEqual(list(reports(roads, local, 2)), [(0, 1, 2), (1, 0, 2)])

    def test_exact_cap_counts_unmarked_interior_and_allows_oversize_singleton(self):
        roads = [(4, 1, [(37, 25001, 3), (4, 10000, 3), (1, 1, 3), (9, 14999, 3)])]
        points = {0: {0, 1, 3}}
        self.assertEqual(list(reports(roads, points, 25000)), [(0, 0, 1), (0, 1, 3)])
        self.assertEqual(len(list(reports(roads, points, 24999))), 3)
        for unlimited in (None, -1):
            self.assertEqual(list(reports(roads, points, unlimited)), [(0, 0, 4)])

    def test_all_physical_worlds_and_all_shorter_report_lists(self):
        for sites, roads in tiny_panels():
            singles = intervals(roads, 0)
            for k in (1, 2):
                panel = Physical(roads, sites, k)
                a, b = panel.labels()
                for local in (False, True):
                    with self.subTest(roads=roads, k=k, local=local):
                        points = marks(roads, sites, a, b, local=local)
                        got = {(e, j, 1) for e, positions in points.items() for j in positions}
                        # Hide one raw status while revealing every other status.
                        needed = {q for q in singles if not panel.sufficient(
                            [ids for p, ids in singles.items() if p != q], local)}
                        self.assertEqual(got, needed)
                        for cap in (0, 2, -1):
                            choices = intervals(roads, cap)
                            plan = list(reports(roads, points, cap))
                            self.assertEqual(plan, sorted(set(plan)))
                            self.assertTrue(panel.sufficient([choices[q] for q in plan], local))
                            self.assertEqual(len(plan), panel.fixed_cost(choices.values(), local))

    def test_invalid_interval(self):
        roads = [(0, 1, [(2, 100, 3)])]
        for points, cap in [({0: {-1}}, 0), ({0: {1}}, None), ({0: {0}}, -2),
                            ({-1: {0}}, 0), ({1: {0}}, 0), ({0: {0}}, False),
                            ({0: {0}}, 1.0), ({0: {False}}, 0)]:
            with self.subTest(points=points, cap=cap), self.assertRaises(ValueError):
                list(reports(roads, points, cap))
        for length in (0, -1, False, None, 1.0):
            with self.subTest(length=length), self.assertRaises(ValueError):
                list(reports([(0, 1, [(2, length, 3)])], {0: {0}}, 0))
        with self.assertRaises(ValueError):
            marks([(0, 1, [])], {0: 0, 1: 1}, {0: 1}, {})

    def test_invalid_loss_labels(self):
        roads = chains((0, 1, 1), (0, 1, 2))
        sites = {101: 0, 37: 1}
        for a, b in [({-1: 1}, {}), ({2: 1}, {}), ({0: 0}, {}), ({0: -1}, {}),
                     ({1: 4}, {}), ({1: True}, {}), ({}, {(0, 0): 1}), ({}, {(1, 0): 1}),
                     ({}, {(0, 2): 1}), ({}, {(0, 1): 4}), ({1: 2}, {(0, 1): 3})]:
            with self.subTest(single=a, double=b), self.assertRaises(ValueError):
                marks(roads, sites, a, b, local=True)
