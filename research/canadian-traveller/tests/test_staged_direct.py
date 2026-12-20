"""Second certificate, integer knapsack without multipliers or thresholds."""
from fractions import Fraction
import itertools
import random
from pathlib import Path
import subprocess
import tempfile
import unittest

from experiments.staged_audit.direct import solve, premiums, priority

ROOT = Path(__file__).resolve().parents[1]


def brute(rows):
    cases = [(sum(q for q, _ in t), sum(w for _, w in t)) for t in itertools.product(*rows)]
    reference = []
    for cap in range(max(q for q, _ in cases) + 1):
        lengths = [d for q, d in cases if q <= cap]
        reference.append((min(lengths), lengths.count(min(lengths))) if lengths else None)
    return reference


class Direct(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.bin = Path(tmp.name) / 'direct'
        subprocess.run(['g++', '-std=c++17', '-O3', '-DNDEBUG', '-Wextra', '-Wall', '-Wpedantic',
                        ROOT / 'experiments/staged_audit/direct.cpp', '-o', cls.bin], check=True)

    def test_allocations_with_gaps(self):
        rng = random.Random(20081)
        for _ in range(80):
            rows = []
            for _ in range(rng.randrange(1, 6)):
                n = rng.randrange(1, 6)
                rows.append(list(zip(sorted(rng.sample(range(10), n)),
                                     sorted(rng.sample(range(10, 20), n), reverse=True))))
            self.assertEqual(solve(self.bin, rows), brute(rows))

    def test_all_priorities(self):
        rng = random.Random(20082)
        for _ in range(75):
            direct = [rng.randrange(5, 25) for _ in range(rng.randrange(1, 6))]
            rows = []
            for d in direct:
                k = rng.randrange(1, 6)
                prices = [0, *sorted(rng.sample(range(1, 11), k - 1))]
                rows.append(list(zip(prices, sorted(rng.sample(range(d, 2*d+1), k),
                                                    reverse=True))))
            trial = [(sum(q for q, _ in c), max(Fraction(w, d) for (_, w), d in zip(c, direct)),
                      sum(w for q, w in c)) for c in itertools.product(*rows)]
            result = priority(self.bin, direct, rows)
            for i, (r, total, count) in enumerate(result):
                allowed = [(m, w) for q, m, w in trial if q <= i]
                self.assertEqual((r, total), min(allowed))
                self.assertEqual(count, allowed.count(min(allowed)))
            self.assertEqual(len(result), 1 + max(q for q, _, _ in trial))

    def test_saturation(self):
        rows = [[(0, 2), (1, 1)]] * 100
        table = solve(self.bin, rows)
        self.assertEqual(table[50], (150, None))
        self.assertEqual(table[100], (100, 1))
        self.assertEqual(table[99], (101, 100))

    def test_nonzero_premium(self):
        rows = [[(0, 120), (1, 100)], [(0, 6), (1, 4)]]
        result = premiums(self.bin, [100, 3], rows)
        self.assertEqual(result['floor'], [4, 3])
        self.assertEqual(result['required'], 1)
        self.assertEqual(result['unconstrained'], [126, 106, 104])
        self.assertEqual(result['premium'], [None, 18, 0])
        self.assertEqual(result['first_zero'], 2)

    def test_bad_inputs(self):
        data = '2\n2 0 5 2 3\n1 1 3\n'
        for broken in [data + '0', data[:-4], data.replace('1 1 3', '1 -1 3'),
                       data.replace('2 3', '0 3'), data.replace('5 2 3', '5 2 5'),
                       '0\n', '1\n0\n']:
            p = subprocess.run([self.bin], input=broken, text=True, capture_output=True)
            self.assertNotEqual(p.returncode, 0, broken)


if __name__ == '__main__':
    unittest.main()
