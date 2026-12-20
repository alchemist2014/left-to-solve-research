"""Aggregate results, distribution summaries and optimizer receipts."""
from copy import deepcopy
from fractions import Fraction
import gzip
import json
from pathlib import Path
import tempfile
import unittest

from experiments.staged.panel import (metrics, point, ceilings, record, check_record,
                                      compare_file, encode_curve, breakpoints)


class Report(unittest.TestCase):
    def setUp(self):
        self.data = ([(22, 11), (11, 22)], [50, 12],
                     [[(0, 100), (1, 91), (2, 50)], [(0, 22), (1, 12)]])

    def test_metrics(self):
        q = point(self.data[2], 1)
        self.assertEqual(q, [1, 1])
        line = metrics(self.data, q)
        self.assertEqual(line['maximum'], [91, 50])
        self.assertEqual(line['sum_cm'], 103)
        self.assertEqual(line['sum_extra_cm'], 41)
        self.assertEqual(line['p95_extra_cm'], 41)
        self.assertEqual(line['sum_checks'], 2)
        self.assertEqual(line['max_checks'], 1)
        self.assertEqual(line['above_125'], 1)
        self.assertEqual(line['users'], 2)
        self.assertEqual(line['shorter'], 2)
        self.assertEqual(line['shortest'], 1)
        self.assertEqual(line['worst_pair'], [22, 11])
        self.assertEqual(point(self.data[2], 3), [2, 1])
        for bad in [[1], [True, 1], [1, 3], [0, 0, 0]]:
            with self.assertRaises(ValueError):
                metrics(self.data, bad)
        self.assertEqual(ceilings(self.data, [100, 125])[0]['metrics']['sum_checks'], 3)
        truncated = (self.data[0], self.data[1], [self.data[2][0][:-1], self.data[2][1]])
        self.assertEqual(ceilings(truncated, [125]), [dict(percent=125, missing=1)])

    def test_independent_replay(self):
        for mode, opt in [('total', 112), ('worst', 113)]:
            r = record(self.data, 1, mode)
            self.assertEqual(r['costs']['sum_cm'], opt)
            self.assertEqual(r['optima'], 1)
            self.assertEqual(json.loads(json.dumps(r)), r)
            check_record(self.data, r)
            for bad in [{'cap': 1.0}, {'objective': 'bad'}, {'optima': True},
                        {'ceiling_range': [[8, 7], [9, 7]]}, {'costs': {}}]:
                with self.assertRaises(ValueError):
                    check_record(self.data, r | bad)
            copy = deepcopy(r)
            copy['proof']['choices'].reverse()
            with self.assertRaises(ValueError):
                check_record(self.data, copy)
            with self.assertRaises(ValueError):
                check_record(tuple(x[::-1] for x in self.data), r)

    def test_writing(self):
        profile = [(Fraction(2), 126, 1), (Fraction(4, 3), 124, 3),
                   (Fraction(4, 3), 104, None)]
        d = dict(unconstrained=[126, 106, 104], total_counts=[1, 1, 1])
        curve = encode_curve(d, profile)
        self.assertEqual(curve.decode().splitlines()[2], '1,106,4,3,124,18,1,3')
        self.assertEqual(breakpoints(d, profile)['increases'], 0)
        with tempfile.TemporaryDirectory() as w:
            p = Path(w) / 'table.csv.gz'
            compare_file(p, curve, create=True)
            self.assertEqual(gzip.decompress(p.read_bytes()), curve)
            compare_file(p, curve)
            with self.assertRaises(ValueError):
                compare_file(p, curve + b'1', create=True)
            self.assertEqual(gzip.decompress(p.read_bytes()), curve)


if __name__ == '__main__':
    unittest.main()
