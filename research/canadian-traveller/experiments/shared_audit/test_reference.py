"""Raw input and threshold cache checks, separate from the study exporter."""
from hashlib import sha256
from pathlib import Path
import tempfile
import unittest

from .reference import build, snapshot


RAW = """6 6
0 2 8 1 1
3 2 1 1 1
3 1 1 1 1
4 0 6 1 1
4 5 3 1 1
1 5 6 1 1
"""
SITES = {82: 1, 37: 0}
EXPORT = """2 2 2 6 6
37 0 0
82 1 1
0 1 10 3 3 3 0 1 2 0 8 9 0 1 2
0 1 15 3 3 3 3 4 5 0 6 9 0 6 9
"""


class Reference(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.path = Path(work.name)
        self.source = self.path / 'raw.txt'
        self.source.write_text(RAW)
        self.cache = self.path / 'index.txt'

    def test_exact_export_and_index(self):
        export = sha256(EXPORT.encode()).hexdigest()
        info = build(self.source, SITES, self.cache, export=export)
        self.assertEqual(info['index'], snapshot(self.cache))
        self.assertEqual(info['exported'], export)
        self.assertEqual(info['sites'], [37, 82])
        self.assertEqual(info['pairs'], 2)
        self.assertEqual(info['chains']['retained_segments'], 6)
        self.assertEqual(info['directions'], 4)
        self.assertEqual(info['mandatory_steps'], 0)
        self.assertEqual(self.cache.read_text().splitlines()[0], '2 2 2 6')

    def test_bad_order_and_missing_direction_rejected(self):
        for changed in (EXPORT.replace('37 0 0', '37 1 0'),
                        EXPORT.replace('10 3 3 3', '10 3 0 3')):
            with self.assertRaisesRegex(ValueError, 'export'):
                build(self.source, SITES, self.cache,
                      export=sha256(changed.encode()).hexdigest())
            self.assertFalse(self.cache.exists())

    def test_partial_reversal_and_compulsory_link(self):
        # All sites strongly connected. Removing 0--2 disconnects 0 only.
        self.source.write_text("5 6\n0 2 1 1 1\n2 3 2 1 1\n4 3 4 0 1\n"
                               "4 1 5 1 1\n2 1 16 1 1\n1 2 19 1 0\n")
        info = build(self.source, {37: 0, 82: 1, 96: 2}, self.cache)
        self.assertEqual(info['mandatory_steps'], 4)
        self.assertEqual(info['directions'], 6)
        self.assertEqual(info['pairs'], 6)

    def test_no_partial_success_on_disconnection(self):
        self.source.write_text(RAW.replace('8 1 1', '8 1 0').replace('4 0 6 1 1', '4 0 6 0 1'))
        with self.assertRaises(ValueError):
            build(self.source, SITES, self.cache)
        self.assertFalse(self.cache.exists())


if __name__ == '__main__':
    unittest.main()
