"""Exact sparse pricing and independently recomputed paired-end penalties."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from .prices import encode, penalties
from .reference import build
from .test_reference import RAW, SITES


BINARY = os.environ.get('CTP_SHARED_PRICES')
WEIGHTS = [[0, 1, 2], [0, 2, 5], [2, 2, 8]]
EXAMPLE = {'den': 10, 'claims': [[37, 82, 7, WEIGHTS]]}
LENGTHS = [[8, 1, 1], [6, 3, 6]]
ARCS = [(0, 0), (0, 1), (1, 0), (1, 1)]


class Prices(unittest.TestCase):
    def test_integer_ceiling(self):
        request, stats = encode(EXAMPLE, SITES, LENGTHS, ARCS, 0)
        self.assertEqual(request, 'W 37 82 7 3 0 1 2 0 2 5 2 2 8\n')
        self.assertEqual(stats['lower'], 1)
        self.assertEqual(stats['penalty'], 0)
        self.assertEqual(stats['numerator'], 7)

    def test_opposite_directions_and_caps(self):
        weights = {(0, 2): 16, (1, 2): 20}
        for cap, want in ((-1, 26), (10, 26), (9, 16), (0, 6)):
            result = penalties(LENGTHS, ARCS, weights, 10, cap)
            self.assertEqual(result['penalty'], want)

    def test_reject_bad_price(self):
        for den in (False, 0, -1, 1.0):
            with self.assertRaises(ValueError):
                encode(dict(EXAMPLE, den=den), SITES, LENGTHS, ARCS, 0)
        for bad in ([[0, 1, 0]], [[0, 4, 1]], [[4, 1, 1]], [[0, -1, 1]],
                    [[True, 1, 1]], [[0, 1, 0.5]], [[0, 1, 1], [0, 1, 2]]):
            with self.assertRaises(ValueError):
                encode({'den': 1, 'claims': [[37, 82, 7, bad]]}, SITES, LENGTHS, ARCS, 0)

    @unittest.skipUnless(BINARY, 'set CTP_SHARED_PRICES')
    def test_exact_minimum(self):
        with TemporaryDirectory() as parent:
            raw, cache = Path(parent)/'raw.txt', Path(parent)/'index.txt'
            raw.write_text(RAW)
            build(raw, SITES, cache)
            for candidate in (7, 6, 8):
                request = f'W 37 82 {candidate} 3 0 1 2 0 2 5 2 2 8\nW 82 37 0 1 1 1 100\n'
                result = subprocess.run([BINARY, cache], input=request,
                                        text=True, capture_output=True, timeout=15)
                self.assertEqual(result.returncode == 0, candidate == 7, result.stderr)


if __name__ == '__main__':
    unittest.main()
