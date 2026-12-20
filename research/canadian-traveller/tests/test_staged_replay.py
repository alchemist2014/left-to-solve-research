"""Reject mistaken pair order, prices, claims and partial replays."""
import copy
import sys
import tempfile
import unittest
from pathlib import Path

from experiments.staged.catalog import rows, clipped, configure, pack
from experiments.staged_audit.replay import stream_check


class Tables(unittest.TestCase):
    def setUp(self):
        self.reference = {(11, 22): (20, 31), (22, 11): (15, 21)}
        self.records = [[22, 11, 15, [[0, 21], [2, 16], [4, 15]]],
                        [11, 22, 20, [[0, 31], [1, 30], [4, 20]]]]

    def test_curves(self):
        pairs, direct, curves = rows(self.records, self.reference, 4, full=True)
        self.assertEqual(pairs, [(22, 11), (11, 22)])
        self.assertEqual(direct, [15, 20])
        self.assertEqual(clipped(curves, 2), [[(0, 21), (2, 16)], [(0, 31), (1, 30)]])
        self.assertEqual(pack((pairs, direct, curves)),
                         '22 11 15 3 0 21 2 16 4 15\n11 22 20 3 0 31 1 30 4 20\n')
        self.assertEqual(configure(25000, [[3, 5, 2]], 4), '25000 1\n3 5 2\n4\n')

    def test_bad_tables(self):
        bad = [self.records[::-1], self.records[1:], [self.records[0]]*2,
               self.records + [self.records[1]]]
        for field, value in [(0, 11), (1, True), (2, 15.0), (2, 13), (3, []),
                             (3, [[0, 22]]), (3, [[1, 21]]), (3, [[0, 21], [5, 15]]),
                             (3, [[0, 21], [True, 15]]), (3, [[0, 21], [1, 14]]),
                             (3, [[0, 21], [0, 15]]), (3, [[0, 21], [3, 21]]),
                             (3, [[0, 21], [3, 20]])]:
            trial = copy.deepcopy(self.records)
            trial[0][field] = value
            bad.append(trial)
        for records in bad:
            with self.subTest(records=records), self.assertRaises(ValueError):
                rows(records, self.reference, 4, full=True)

    def test_frozen_receipt(self):
        from experiments.staged_audit.replay import check_directory, save_receipt
        from unittest.mock import patch
        with tempfile.TemporaryDirectory() as t:
            folder = Path(t)
            frozen = folder / 'archive'
            frozen.mkdir()
            work = folder / 'scratch'
            work.mkdir()
            name = 'frontiers.json'
            with patch('experiments.staged_audit.replay.HERE', frozen):
                check_directory(work)
                for dest in (frozen, frozen / 'nested', work / '..' / 'archive'):
                    with self.assertRaises(ValueError):
                        check_directory(dest)
                contents = b'expected\n'
                (frozen / name).write_bytes(contents)
                with self.assertRaises(ValueError):
                    save_receipt(work / name, b'corrupted\n')
                self.assertFalse((work / name).exists())
                (work / name).symlink_to(frozen / name)
                with self.assertRaises(ValueError):
                    save_receipt(work / name, contents)
                self.assertEqual((frozen / name).read_bytes(), contents)
                save_receipt(work / 'trial.json', contents)
                self.assertEqual((work / 'trial.json').read_bytes(), contents)

    def test_both_statuses(self):
        left = [sys.executable, '-c', 'import sys;print(sys.stdin.read())']
        right = [sys.executable, '-c', "import sys;print(sys.stdin.read())"]
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            self.assertEqual(stream_check(left, right, '{"ok":42}', work), {'ok': 42})
            for a, b in [(1, 0), (0, 1), (2, 3)]:
                start = left[:2] + [left[2] + f';sys.exit({a})']
                finish = right[:2] + [right[2] + f';sys.exit({b})']
                with self.assertRaises(ValueError):
                    stream_check(start, finish, '{}', work)
            with self.assertRaises(ValueError):
                stream_check(left, right, '{"x":1,"x":2}', work)


if __name__ == '__main__':
    unittest.main()
