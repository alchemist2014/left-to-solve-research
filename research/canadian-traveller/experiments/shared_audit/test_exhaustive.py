"""Enumerate all legal lists, raw simple routes and all original single deletions."""
import os
from pathlib import Path
import random
import tempfile
import unittest

from .raw_cases import Case, compare


SERVICE = os.environ.get('CTP_SHARED')
REPLAY = os.environ.get('CTP_SHARED_AUDIT')


def two_routes(a, b):
    return Case(2, [0, 1], [(0, 1, a), (0, 1, b)])


def sharing(price):
    links = []
    for s in (0, 1):
        links.extend([(s, 3, [(5, 1), (5, 1)]), (s, 2, [(5, 1)]),
                      (3, s, [(100, 1)]), (s, 1-s, [(100, 1)])])
    links.append((2, 3, [(price, 1)]))
    return Case(4, [0, 1, 3], links)


@unittest.skipUnless(SERVICE and REPLAY, 'set CTP_SHARED and CTP_SHARED_AUDIT')
class Exhaustive(unittest.TestCase):
    totals = {}

    @classmethod
    def tearDownClass(cls):
        if cls.totals:
            print('Raw exhaustive totals', cls.totals, flush=True)

    def check_case(self, case, expected=None):
        with tempfile.TemporaryDirectory() as tmp:
            result, counts = compare(case, Path(tmp), SERVICE, REPLAY)
        for k, v in counts.items():
            self.totals[k] = self.totals.get(k, 0) + v
        if expected is not None:
            self.assertEqual(result, expected)

    def test_parallel_and_recovery_equality(self):
        self.check_case(two_routes([8, 1, 1], [6, 3, 6]), [2, 1, 1, 1, 1])
        self.check_case(two_routes([7, 1, 2], [6, 2, 6]), [1]*5)
        self.check_case(two_routes([7, 1, 2], [6, 1, 6]), [2, 1, 1, 1, 1])

    def test_rerouting_at_the_clear_bound(self):
        for price, expected in ((10, 1), (15, 1), (16, 2)):
            self.check_case(sharing(price), [expected]*5)

    def test_mixed_reversals_mandatory_only_for_some(self):
        self.check_case(Case(3, [0, 1, 2], [
            (0, 1, [4, 7]), (1, 2, [2, (3, 1), 5]), (1, 2, [6, 11]),
            (2, 1, [(4, 1)])]))

    def test_cap_boundaries_oversize_and_ties(self):
        self.check_case(two_routes([80000, 5000, 5000], [54000, 15000, 21000]))
        self.check_case(two_routes([80000, 5001, 5000], [54000, 15001, 21000]))
        self.check_case(Case(3, [0, 1, 2], [
            (0, 1, [20000, 5000]), (1, 2, [25001, 24999]), (2, 0, [80001])]))

    def test_seeded_directed(self):
        rng = random.Random(411983)
        for index in range(12):
            links = []
            for s, t in [(0, 1), (1, 2), (2, 0), (0, 1)]:
                count = rng.randint(1, 2)
                steps = [(rng.choice([1, 2, 5000, 10001, 25000, 50001]), rng.choice([1, 3]))
                         for _ in range(count)]
                links.append((s, t, steps))
            self.check_case(Case(3, [0, 1, 2], links, seed=90+index))


if __name__ == '__main__':
    unittest.main()
