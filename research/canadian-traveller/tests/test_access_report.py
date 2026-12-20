"""Exercise the complete proof and archive on a four-chain panel."""

import unittest


class Report(unittest.TestCase):
    def test_crosscheck_closures_and_coverage(self):
        from experiments.access.report import analysis

        roads = [(0, 1, [(0, 3, 3)]), (0, 1, [(1, 2, 3)]), (1, 2, [(2, 3, 3)]), (1, 2, [(3, 1, 3)])]
        arch = analysis(roads, {10: 0, 20: 2}, {}, {(0, 1): 3, (2, 3): 3})
        row = arch["strategies"]["250m"]
        self.assertEqual([p["checked"] for p in row["rounds"]], [4, 3, 3, 3])
        self.assertEqual(row["sequential"]["worst"], 3)
        self.assertEqual(row["first_matching"], 2)
        self.assertEqual(arch["loss_summary"]["all_single_survivors"], 2)
        self.assertEqual(arch["loss_summary"]["all_double_survivors"], 0)
        self.assertEqual(arch["loss_summary"]["double_incidences"], 4)
        self.assertEqual(arch["loss_summary"]["double_positions"], 4)
        self.assertEqual(arch["loss_summary"]["single_incidences"], 0)

    def test_reject_truncated_or_wrong_output(self):
        from experiments.access.report import matching

        with self.assertRaises(ValueError):
            matching(b"1 2 0 0\n", b"1 2 0 1 0 1\n", {}, {1: 0, 2: 1}, 2)
        rows = b"1 2 0 0\n2 1 0 0\n"
        with self.assertRaises(ValueError):
            matching(rows, rows, {1: 1}, {1: 0, 2: 1}, 2)
        self.assertEqual(matching(rows, rows, {}, {1: 0, 2: 1}, 2), ({}, {}))
