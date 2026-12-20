"""Regression checks for complete family records and exact phase accounting."""
import unittest

from checks.short import _family
from checks.short_audit import mask_count


COUNTERS = ("assignments", "feasible_pairs", "unreachable_pairs", "phases",
            "walks", "with_history", "covered", "early_successes", "exhaustions")


class FamilyRecords(unittest.TestCase):
    def test_two_vertices_includes_explicit_zero_counters(self):
        row = _family(2, (1, 2, 8), None)
        self.assertFalse(set(COUNTERS).difference(row))
        self.assertEqual(tuple(row[k] for k in COUNTERS), (7, 6, 8, 12, 36, 0, 12, 0, 0))


class ValidateFamily(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from checks.short_audit import validate

        cls.validate = staticmethod(validate)
        cls.row = _family(3, (1, 5), None)

    def test_generated_rows(self):
        for row in (_family(2, (1, 2, 8), None), self.row):
            self.assertEqual(tuple(row[k] for k in COUNTERS[:3]),
                             mask_count(row["n"], len(row["weights"])))
            self.validate(row)

    def test_both_early_arrivals_and_split_histories_are_legal(self):
        # Verified four-vertex totals. Some offsets finish before coverage.
        # Others reach coverage through multiple distinct observation histories.
        joint = dict(n=4, assignments=117649, feasible_pairs=915660, unreachable_pairs=496128)
        early = dict(joint, weights=[1, 2, 8], phases=2689464, walks=8068392,
                     with_history=858144, covered=1825560, early_successes=17280, exhaustions=2574432)
        split = dict(joint, weights=[1, 31, 32], phases=2519064, walks=7557192,
                     with_history=687744, covered=1832496, early_successes=2592, exhaustions=2057112)
        self.assertLess(early["covered"], 2 * early["feasible_pairs"])
        self.assertGreater(split["covered"], 2 * split["feasible_pairs"])
        self.validate(early)
        self.validate(split)

    def test_reject_each_missing_counter_even_when_zero(self):
        for key in COUNTERS:
            row = dict(self.row)
            del row[key]
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.validate(row)

    def test_reject_noninteger_negative_or_changed_counts(self):
        for key in COUNTERS:
            count = self.row[key]
            for value in (None, str(count), float(count), False, -1, count + 1):
                with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                    self.validate(dict(self.row, **{key: value}))
        # Equal and opposite errors preserve the total outcomes.
        with self.assertRaises(ValueError):
            self.validate(dict(self.row, early_successes=-1, exhaustions=361))

    def test_reject_wrong_mask_counts_even_if_total_pairs_and_history_balance(self):
        with self.assertRaises(ValueError):
            self.validate(dict(self.row, feasible_pairs=371, unreachable_pairs=379, with_history=122))

    def test_reject_missing_coverage_with_other_equations_intact(self):
        # Each of 744 offsets must end with all three rules succeeding at some
        # state. One missing covered state requires at least three early wins.
        for early in (0, 1, 2):
            with self.subTest(early=early), self.assertRaises(ValueError):
                self.validate(dict(self.row, covered=743, early_successes=early,
                                   exhaustions=363 - early))

    def test_reject_absent_or_impossible_phases(self):
        with self.assertRaises(ValueError):
            self.validate(dict(self.row, phases=0, walks=0, with_history=0,
                               covered=0, early_successes=0, exhaustions=0))
        with self.assertRaises(ValueError):
            self.validate(dict(self.row, covered=865, exhaustions=0))
