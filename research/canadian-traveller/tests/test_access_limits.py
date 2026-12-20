"""Exact independent bounds used for the historical panel."""

import unittest


class Limits(unittest.TestCase):
    def test_disjoint_edges_and_pinned_cost(self):
        from experiments.access_audit.limits import verify

        w = {i: 1 for i in range(4)}
        a, b = {}, {(0, 1): 1, (2, 3): 2}
        got = verify(w, a, b, [0, 2], 3)
        self.assertEqual((got["clear"], got["worst"], got["lower"]), (2, 3, 3))
        self.assertEqual((got["components"], got["max_component"], got["saving_bound"]), (2, 2, 1))
        for order, cost in [
            ([0, 2], 2),
            ([0, 2], 4),
            ([0], 3),
            ([0, 2, 2], 3),
            ([0, 2, 3], 4),
            ([0, False], 3),
            ([0, 2, 7], 3),
        ]:
            with self.subTest(order=order, cost=cost), self.assertRaises(ValueError):
                verify(w, a, b, order, cost)

    def test_conditional_second_question(self):
        from experiments.access_audit.limits import verify

        # Chain 5 carries all single losses of chain 7, plus another.
        w = {5: 3, 7: 1, 8: 1, 9: 1, 10: 1, 11: 1}
        a = {5: 7, 7: 6}
        b = {(5, 8): 8, (8, 9): 1, (10, 11): 1}
        got = verify(w, a, b, [5, 7, 8, 10], 7)
        self.assertEqual(got["lower"], 7)
        self.assertEqual(got["worst"], 7)
        self.assertEqual(got["clear"], 6)
        self.assertEqual(got["costs"], [4, 4, 6, 7])
        with self.assertRaises(ValueError):
            verify(w, a, {(5, 8): 1}, [5, 7], 4)
