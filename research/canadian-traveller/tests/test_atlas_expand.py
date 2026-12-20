"""Small adversarial examples for the offline atlas comparison tables."""
import json
import unittest

from atlas.derive import build_cover
from atlas.expand import (align, check_prefix, decode_priority, encode_priority,
                          intervals, purchase_call)


class Intervals(unittest.TestCase):
    def test_preserve_order_overlap_and_long_singletons(self):
        widths = [[10_000, 9_000, 16_000], [25_001]]
        spans = [[1, 0, 1], [0, 1, 2], [0, 0, 2]]
        self.assertEqual(intervals(widths, spans, 25_000),
                         [[1, 0, 1, 25_001], [0, 1, 2, 25_000], [0, 0, 2, 19_000]])
        self.assertEqual(intervals(widths, [], 25_000), [])
        roads = [(0, 1, [(i, cm, 3) for i, cm in enumerate(widths[0])])]
        self.assertRaises(ValueError, build_cover, roads, spans[1:], 25_000)
        self.assertRaises(ValueError, intervals, widths, spans, 24_999)
        self.assertRaises(ValueError, intervals, widths, spans * 2, 25_000)

    def test_reject_malformed_segments_and_ranges(self):
        for bad in (0, -1, True, 1.0, "1", None):
            with self.subTest(segment=bad):
                self.assertRaises(ValueError, intervals, [[bad]], [[0, 0, 1]], 25_000)
        for span in ([-1, 0, 1], [1, 0, 1], [0, -1, 1], [0, 0, 0], [0, 0, -1],
                     [0, 1, 1], [0, 0, 2], [False, 0, 1], [0, False, 1], [0, 0, True],
                     [0, 0], [0, 0, 1, 2]):
            with self.subTest(span=span):
                self.assertRaises(ValueError, intervals, [[1]], [span], 25_000)
        self.assertRaises(ValueError, intervals, [[1]], [[0, 0, 1]], True)

    def test_exact_prefix_including_empty(self):
        full = [[7, 0, 1], [7, 2, 1], [5, 0, 2]]
        for count in range(4):
            check_prefix(full, full[:count], count)
        for current, count in ((full[1:], 2), (full[::-1], 3), (full, 4), (full, 2),
                               (full[:-1], -1), (full[:1], True), ([], 1)):
            with self.subTest(current=current, count=count):
                self.assertRaises(ValueError, check_prefix, full, current, count)


class DirectedTrips(unittest.TestCase):
    def setUp(self):
        self.base = [[s, t, 100, 0] for s in (1, 2, 3) for t in (1, 2, 3) if s != t]
        self.pairs = sorted([row[:2] for row in self.base], key=lambda p: (p[1], p[0]))
        self.values = [[s, t + 100] for s, t in self.pairs]

    def test_order_both_directions(self):
        self.assertEqual(align(self.base, self.pairs, self.values),
                         [[s, t + 100] for s, t, *_ in self.base])

    def test_no_silent_truncation_or_overwrite(self):
        b, p, v = self.base, self.pairs, self.values
        for case in ((b, p[:-1], v), (b, p, v[:-1]), (b, p, v + v[:1]),
                     (b, p[:-1], v[:-1]), (b, p + p[:1], v + v[:1]),
                     (b, p[:-1] + p[:1], v), (b[:-1] + b[:1], p, v),
                     (b, [[2, True]] + p[1:], v), (b, p[:-1] + [[3, 3]], v)):
            with self.subTest(case=case):
                self.assertRaises(ValueError, align, *case)

    def test_match_rule_and_exact_purchases_not_call_number(self):
        a, b = [9308, 0, 2], [9320, 0, 4]
        calls = {"250m-00": {"extras": []}, "250m-01": {"extras": [b]},
                 "250m-02": {"extras": [a]}, "250m-04": {"extras": [a, b]},
                 "250m2-01": {"extras": [a]}, "100m-02": {"extras": [a]}}
        self.assertEqual(purchase_call(calls, "250m", []), "250m-00")
        self.assertEqual(purchase_call(calls, "250m", [a]), "250m-02")
        self.assertEqual(purchase_call(calls, "250m", [b, a]), "250m-04")
        self.assertRaises(ValueError, purchase_call, calls, "500m", [a])
        self.assertRaises(ValueError, purchase_call, calls, "250m", [b, b])
        calls["250m-06"] = {"extras": [a]}
        self.assertRaises(ValueError, purchase_call, calls, "250m", [a])


class Priority(unittest.TestCase):
    def test_ratio_first_can_cost_more_at_a_larger_budget(self):
        rows = [[0, 125, 2, 1, 125, 0], [1, 121, 2, 1, 121, 0],
                [2, 118, 3, 2, 124, 6], [3, 118, 3, 2, 118, 0]]
        for end in range(1, len(rows) + 1):
            encoded = json.loads(json.dumps(encode_priority(rows[:end])))
            self.assertEqual(decode_priority(encoded), rows[:end])

    def test_invalid_priority(self):
        first = [0, 125, 2, 1, 125, 0]
        second = [1, 121, 3, 2, 124, 3]
        for rows in ([], [second], [first, first], [first, second[:-1]],
                     [first, [2, *second[1:]]], [first, [1, 126, 3, 2, 126, 0]],
                     [first, [1, 121, 3, 0, 124, 3]], [first, [1, 121, 3, -1, 124, 3]],
                     [first, [1, 121, 3, 2, 124, 2]], [first, [1, 121, 3, 2, 120, -1]],
                     [first, second, [2, 120, 5, 3, 121, 1]]):
            with self.subTest(rows=rows):
                self.assertRaises(ValueError, encode_priority, rows)
        for index in range(6):
            bad = second.copy()
            bad[index] = True
            with self.subTest(index=index):
                self.assertRaises(ValueError, encode_priority, [first, bad])

    def test_no_roundoff_in_ratio_order(self):
        # The two distinct ratios round to the same binary64 value.
        n = 2**30
        rows = [[0, 29925203063, n + 1, n, 29925203063, 0],
                [1, 29925203063, n, n - 1, 29925203063, 0]]
        self.assertRaises(ValueError, encode_priority, rows)

    def test_reject_empty_or_unreadable_series(self):
        for series in (None, {}, [], "missing"):
            with self.subTest(series=series):
                self.assertRaises(ValueError, decode_priority, series)
