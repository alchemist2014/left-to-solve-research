"""Exact numerical and graph fixtures for the selective return policy."""
from fractions import Fraction as F
import unittest

from ctp.graph import Graph
from ctp.select_rules import Rules, THRESHOLDS, WEIGHTS
from ctp.select_frames import prune, radius_edges, support, targets


N = 1 << 24
EPS = F(1, 2**150)


class Prices(unittest.TestCase):
    def test_phase_settings_and_witness_prices(self):
        for enabled, c, high, split in (
            (True, 6655, 8700, 9217168),
            (False, 6538, 8906, 9227637),
        ):
            with self.subTest(enabled=enabled):
                rules = Rules(enabled)
                self.assertEqual(rules.split_count, split)
                self.assertEqual(rules.c, F(c, 10000))
                self.assertEqual(rules.H, F(high, 10000))
                self.assertEqual(rules.T, F(2*c-10000, 10000))
                self.assertEqual(rules.lam, F(2*c-5220, 10000))
                self.assertEqual(rules.B, F(12610-high, 10000))
                r = 1720 if enabled else 0
                slope = F(c-r, high-r) - F(1, N)
                self.assertEqual(rules.M_H, slope)
                self.assertEqual(rules.L_dagger, F(522, 1000) - (1-rules.H)/(1+slope))

    def test_exact_order_endpoints_and_response_counts(self):
        # The first bin uses the rounded M. Rounding both bins together changes I.
        for enabled, price, inner, take, rho in (
            (True, 8090, 1052384927, 3327419648, 8511582),
            (True, 8500, 1271243830, 3126203904, 10838081),
            (True, 8700, 1368674034, 3036627968, 12505478),
            (False, 7856, 835732373, 3574401024, 7371332),
            (False, 8500, 1149829171, 3303587584, 10536091),
            (False, 8906, 1324500857, 3152986112, 14446195),
        ):
            with self.subTest(enabled=enabled, price=price):
                rules = Rules(enabled)
                self.assertEqual(rules.bins(F(price, 10000)), (inner, take))
                self.assertEqual(rules.rho(F(price, 10000)), rho)

    def test_price_just_above_a_dyadic_boundary_loses_one_count(self):
        for enabled in (True, False):
            rules = Rules(enabled)
            shift = F(172, 1000) if enabled else 0
            price = shift + (rules.c-shift)*F(4, 3)
            self.assertEqual(rules.bins(price)[1], 3 << 30)
            self.assertEqual(rules.bins(price+EPS)[1], (3 << 30)-256)
            allowance = F(969 if enabled else 942, 10000)
            price = 1 - allowance*F(3, 2)
            count = 2*N//3
            self.assertEqual(rules.rho(price), count)
            exact = 1 - allowance*N/count
            self.assertEqual(rules.rho(exact), count)
            self.assertEqual(rules.rho(exact-EPS), count-1)

    def test_public_mixture_has_the_prescribed_mass_at_each_price(self):
        expected = (
            9022, 8944, 8863, 8783, 8703, 8624, 8547, 8469, 8384, 8298, 8212, 8124,
            8040, 7951, 7869, 7781, 7700, 7613, 7530, 7447, 7362, 7282, 7197, 7118,
            7033, 6954, 6871, 6792, 6711, 6630, 6553, 6471, 6395, 6313, 6238, 6156,
            6083, 6002, 5928, 5850, 5773, 5698, 6735, 7193, 7094, 7021, 6928, 6846,
            6765, 6674, 6601, 6505, 6443, 6334, 6280, 6166, 6102, 5994, 5927, 5829,
            5732, 5576, 5416, 5259, 5091, 4948, 4766, 4638, 4453, 4326, 4149, 4019,
            3854, 3714, 3559, 3415, 3264, 3116, 2978, 2892, 2857, 2785, 2691, 2525,
            2392, 2237, 2096, 1949, 1800, 1663, 1507, 1379, 1217, 1098, 936, 814,
            653, 530, 373, 247, 385, 845, 623, 366, 122,
        )
        self.assertEqual(tuple(WEIGHTS), expected)
        self.assertEqual(1890998 + 14341212 + sum(WEIGHTS), N)
        self.assertEqual(list(THRESHOLDS), [F(7393+15*i, 10000) for i in range(105)])


class Geometry(unittest.TestCase):
    def test_support_uses_the_port_component_and_exact_physical_ids(self):
        g = Graph(5, [(0, 0, 1), (0, 1, 1), (0, 1, 1), (1, 2, 1), (3, 4, 1)])
        single = support(g, frozenset({0, 2, 3, 4}), 0, 3)
        self.assertEqual(single.edges, {2, 3})
        self.assertEqual(single.bridges, {2: 1, 3: 2})
        self.assertEqual(single.gate(2), 0)
        self.assertTrue(single.internal(2, 3))
        pair = support(g, frozenset(range(5)), 0, 3)
        self.assertEqual(pair.edges, {1, 2, 3})
        self.assertEqual(pair.bridges, {3: 2})
        isolated = support(g, frozenset({0, 3, 4}), 0, 0)
        self.assertEqual(isolated.block, {0: 0})
        self.assertFalse(isolated.edges)

    def test_radius_recomputes_labels_without_filtered_or_failed_edges(self):
        g = Graph(4, [(0, 1, 2), (0, 1, 4), (1, 2, 3), (2, 0, 6),
                      (2, 0, 6), (1, 1, 1), (2, 3, 1)])
        edges = frozenset(range(7))
        self.assertEqual(radius_edges(g, edges, 0, 5, set()), {0, 1, 2})
        self.assertEqual(radius_edges(g, edges, 0, 5-EPS, set()), {0, 1})
        self.assertEqual(radius_edges(g, edges, 0, 5, {0}), {1})
        self.assertEqual(radius_edges(g, edges-{0}, 0, 6, set()), {1, 3, 4})
        self.assertEqual(radius_edges(g, edges, 0, 0, set()), set())

    def test_closed_walk_at_T_preserves_the_nonbridge_for_a_retry(self):
        # Only X at vertex 3 is eligible. X-u-o costs 320, above R = 246.
        g = Graph(4, [(0, 1, 200), (0, 2, 70), (1, 2, 20), (3, 1, 120)])
        edges = frozenset(range(4))
        for T in (331, 290):
            keep = prune(g, edges, 0, 246, T, {3}, set())
            self.assertEqual(keep, edges)
            self.assertEqual(support(g, keep, 0, 246).bridges, {3: 3})
        for T in (290-EPS, 261):
            keep = prune(g, edges, 0, 246, T, {3}, set())
            self.assertEqual(keep, {1, 2, 3})
            self.assertEqual(set(support(g, keep, 0, 246).bridges), keep)
        self.assertEqual(prune(g, keep, 0, 246, 331, {3}, set()), keep)
        self.assertEqual(prune(g, edges, 0, 246, 331, {3}, {0}), keep)

    def test_port_is_not_an_entry_and_closed_walk_still_needs_radius(self):
        g = Graph(3, [(0, 1, 41), (0, 2, 80), (0, 1, 100)])
        edges = frozenset(range(3))
        self.assertEqual(prune(g, edges, 0, 100, 50, {2}, set()), {1})
        self.assertEqual(prune(g, edges, 0, 90, 331, {2}, set()), {0, 1})

    def test_compulsory_targets_include_departure_vertices_and_both_ends(self):
        g = Graph(5, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1),
                      (0, 2, 4), (2, 3, 1), (3, 4, 2)])
        edges = frozenset(range(7))
        self.assertEqual(set(targets(g, edges, 0, 4, 5-EPS)), {0, 1, 3, 4})
        self.assertEqual(set(targets(g, edges, 0, 4, 5)), {0, 1, 4})
        self.assertEqual(set(targets(g, edges, 0, 4, 6)), {0, 4})
        self.assertEqual(set(targets(g, edges-{5}, 0, 4, 6)), {0, 2, 4})
        self.assertEqual(set(targets(g, edges, 4, 4, 0)), {4})
