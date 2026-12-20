"""Cross-check the optional forward replay on deliberately tiny instances."""

import itertools
import gzip
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from experiments.staged_audit.forward_check import Batch, Tree, coverage, read
from experiments.staged_audit.forward_paths import reports, path_cost


class ForwardTest(unittest.TestCase):
    def test_integrity_before_decoding(self):
        with TemporaryDirectory() as tmp:
            shadow = Path(tmp) / "upper0.json.gz"
            shadow.write_bytes(gzip.compress(b'{"cases": []}'))
            with self.assertRaises(ValueError):
                read(shadow)

    def test_greedy_ends_against_exhaustion(self):
        for size in range(1, 6):
            for lengths in itertools.product([1, 12500, 25001], repeat=size):
                intervals = [
                    (i, j)
                    for i in range(size)
                    for j in range(i + 1, size + 1)
                    if j == i + 1 or sum(lengths[i:j]) <= 25000
                ]
                for left, right in itertools.product(range(size + 1), repeat=2):
                    mask = (1 << left) - 1 | ((1 << right) - 1) << (size - right)
                    best = {0: 0}
                    for lo, hi in intervals:
                        m = ((1 << hi) - (1 << lo)) & mask
                        for x, y in list(best.items()):
                            best[m | x] = min(best.get(m | x, size + 1), y + 1)
                    self.assertEqual(coverage(lengths, left, right), best[mask])

    def test_positions(self):
        edges = [(0, 1, [(13, 8, 3)]), (1, 2, [(10, 2, 3), (11, 1, 1), (12, 3, 3)])]
        target = [(8, 2, 0), (6, 1, 2), (0, -1, 0)]
        # Position 10 meets equality exactly. The last position cannot reverse.
        result = path_cost([0, 1], edges, target, {}, 0, 2)
        self.assertEqual(result, (1, {11, 12}, 14))
        self.assertEqual(path_cost([0, 1], edges, target, {1: 5}, 0, 2), (1, {12}, 14))
        with self.assertRaises(ValueError):
            reports([[0, 0, 1], [0, 0, 1]], edges)

    def test_prefix_claim_and_conditions(self):
        batch = Batch()
        tree = Tree(batch, [0] * 26, {10, 11}, [[1], [1]])
        leaf = dict(
            weights=[[0, 3], [2, 5]],
            hold=[0],
            terms=[[0, 10, 11, 4, 0, [[0, 0, 4]]], [2, 10, 11, 12, 5, []]],
        )
        tree.visit({"split": [2, 10, 11, 1, 0], "1": leaf, "0": leaf})
        self.assertEqual((batch.records, batch.claims, batch.entries), (2, 4, 2))
        self.assertEqual(tree.margins, [5, 5])
        tree.caps[2] = 1
        with self.assertRaises(ValueError):
            tree.visit(leaf)
