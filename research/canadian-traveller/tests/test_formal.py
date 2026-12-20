"""Test the local verifier's result parser without executing proof source."""
import unittest
from formal.check import inspect, confirm


class Receipt(unittest.TestCase):
    def test_depends(self):
        goals = inspect("namespace Travel\ntheorem one (a : Nat)\ntheorem Two.two :\n","Travel")
        self.assertEqual(goals,["Travel.one","Travel.Two.two"])
        report = ("'Travel.one' depends on axioms: [propext, Quot.sound]\n"
                  "'Travel.Two.two' does not depend on any axioms\n")
        self.assertEqual(confirm(report,goals),{"Travel.one":["Quot.sound","propext"],
                                               "Travel.Two.two":[]})
        for invalid in ("",report+report,report.replace("propext","sorryAx"),
                        "bad.lean:1:2: error: unresolved\n"+report):
            with self.assertRaises(ValueError):
                confirm(invalid,goals)

    def test_name_constraints(self):
        for src,name in (("","Travel"),("namespace Travel","Travel"),
                         ("namespace Travel\ntheorem a :","../../Travel"),
                         ("namespace Travel\ntheorem a :\ntheorem a :","Travel")):
            with self.assertRaises(ValueError):
                inspect(src,name)
