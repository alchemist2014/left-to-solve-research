"""Production-independent replay of physical reports, fixed paths and conflicts."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import subprocess
import unittest

from .reference import build
from .test_reference import RAW, SITES


BINARY = os.environ.get('CTP_SHARED_AUDIT')


@unittest.skipUnless(BINARY, 'set CTP_SHARED_AUDIT to the compiled replay checker')
class Replay(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.raw = Path(tmp.name) / 'raw.txt'
        self.index = Path(tmp.name) / 'index.txt'
        self.raw.write_text(RAW)
        build(self.raw, SITES, self.index)

    def run_case(self, cases, expect_error=None):
        run = subprocess.run([BINARY, self.index], input=cases + '\n', text=True,
                             capture_output=True, timeout=20)
        if expect_error is None:
            self.assertEqual(run.returncode, 0, run.stderr)
            return json.loads(run.stdout)
        self.assertNotEqual(run.returncode, 0)
        self.assertIn(expect_error, run.stderr)
        self.assertEqual(run.stdout, '')

    def test_equality_partial_and_opposite_ends(self):
        cases = ['P 0 0', 'F 37 82 10 -1 0', 'F 82 37 10 10 1 0',
                 'P 0 2 0 2 1 1 2 1', 'F 37 82 10 -1 0',
                 'P 2 1 0 1 2', 'F 37 82 10 10 1 0',
                 'P 9 1 1 1 2', 'F 37 82 10 15 1 1',
                 'C 37 82 2 0 2 2 2', 'C 37 82 3 0 2 1 1 2 2',
                 'P -1 2 0 1 2 1 0 3', 'F 37 82 10 10 1 0']
        info = self.run_case('\n'.join(cases))
        self.assertEqual([info[k] for k in ('plans', 'trips', 'failed', 'clauses', 'positions')],
                         [5, 6, 2, 2, 12])

    def test_disprove_and_reject(self):
        for command, reason in (
            ('P 1 1 0 1 2', 'range'), ('P 0 1 0 1 2', 'range'),
            ('P 5 2 0 1 2 0 1 2', 'duplicate'), ('P -1 1 0 2 2', 'extent'),
            ('P -1 1 0 0 0', 'extent'), ('P -1 1 0 -1 1', 'extent'),
            ('F 37 82 10 10 1 0', 'missing report'),
            ('P -1 1 1 0 3\nF 37 82 10 -1 0', 'shorter'),
            ('P -1 2 1 1 2 0 1 2\nF 37 82 10 15 1 1', 'shorter'),
            ('F 37 82 11 -1 0', 'benchmark'), ('F 38 82 10 -1 0', 'site'),
            ('F 37 37 0 0 0', 'trip'), ('F 37 82 10 -1 1 0', 'path'),
            ('C 37 82 0', 'clause'), ('C 37 82 1 0 2', 'refuted'),
            ('C 37 82 2 0 3 2 2', 'refuted'), ('C 37 82 2 0 2 2 3', 'refuted'),
            ('C 37 82 2 0 2 0 2', 'duplicate'), ('C 37 82 1 0 0', 'threshold'),
            ('C 37 82 1 0 4', 'threshold'), ('C 37 82 1 4 1', 'arc'),
            ('C 37 82 2 0 2', 'truncated'), ('C 37 82 2 0 2 2 2 X', 'command')):
            with self.subTest(command=command):
                self.run_case(command, reason)

    def test_recovery_equality_and_one_centimetre(self):
        equal = RAW.replace('2 8', '2 7').replace('3 1 1 1 1', '3 1 2 1 1').replace('5 3', '5 2')
        self.raw.write_text(equal)
        build(self.raw, SITES, self.index)
        self.run_case('P 0 1 0 2 1\nF 37 82 10 10 1 0')
        self.raw.write_text(equal.replace('5 2', '5 1'))
        build(self.raw, SITES, self.index)
        self.run_case('P 0 1 0 2 1\nF 37 82 10 10 1 0', 'missing report')


if __name__ == '__main__':
    unittest.main()
