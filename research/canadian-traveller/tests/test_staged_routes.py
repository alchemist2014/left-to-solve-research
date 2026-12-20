"""Tiny raw networks. Enumerate all simple paths, closures and reports."""
from itertools import permutations
import json
from pathlib import Path
import random
import subprocess
import tempfile
import unittest

from experiments.shared_audit.raw_cases import Case, mask, subsets, line

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / 'experiments'


def marked(case, paid):
    result = set()
    for e, i, n in paid:
        result.update(case.chains[e][2][i:i+n])
    return mask(result)


def all_curves(case, span, common):
    """Return the exact frontier of available distances without chain pricing."""
    fixed = marked(case, common)
    evidence = case.truth()
    choices = {(len(checks), positions | fixed) for checks, positions in case.reports(span)}
    curves = {}
    for pair, (direct, paths) in evidence.items():
        costs = {}
        for (length, _), need in paths.items():
            q = min(q for q, paid in choices if not need & ~paid)
            costs[q] = min(costs.get(q, length), length)
        curve = []
        for q, w in sorted(costs.items()):
            if not curve or w < curve[-1][1]:
                curve.append([q, w])
        curves[pair] = direct, curve
    return curves


def header(span, fixed, cap):
    return line(span, len(fixed)) + ''.join(line(*row) for row in fixed) + line(cap)


class NetworkTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.folder = Path(tmp.name)
        cls.solver, cls.audit = [cls.folder / name for name in ('forward', 'reverse')]
        for source, target in [('staged/forward.cpp', cls.solver),
                               ('staged_audit/reverse.cpp', cls.audit)]:
            subprocess.run(['g++', '-std=c++17', '-DNDEBUG', '-O2', '-Wpedantic', '-Wall',
                            '-Wextra', '-I', ROOT, SRC / source, '-o', target], check=True)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.index = self.work / 'index.txt'

    def run_forward(self, arg, data, success=True):
        p = subprocess.run([self.solver, self.index, arg], input=data, text=True,
                           capture_output=True, timeout=20)
        self.assertEqual(p.returncode == 0, success, p.stderr)
        return p.stdout

    def enumerate(self, case, span, common=()):
        case.export(self.work)
        cap = len(case.link)
        start = header(span, common, cap)
        rows = [json.loads(r) for r in self.run_forward('show', start).splitlines()]
        self.assertEqual([(s, t) for s, t, _, _ in rows],
                         [(s, t) for t in case.sites for s in case.sites if s != t])
        expected = all_curves(case, span, common)
        truth = case.truth()
        choices = {p[0] for p, _ in case.reports(span) if len(p) == 1}
        for s, t, d, curve in rows:
            self.assertEqual((d, [p[:2] for p in curve]), expected[s, t])
            for q, length, personal, path in curve:
                self.assertEqual(q, len(personal))
                self.assertTrue(all(tuple(r) in choices for r in personal))
                need = truth[s, t][1][length, tuple(path)]
                self.assertEqual(need & ~(marked(case, common) | marked(case, personal)), 0)
        return [c for d, c in (expected[s, t] for s, t in permutations(case.sites, 2))]

    def test_equality_and_disconnection(self):
        for backup, first in [([], [[0, 11]]), ([20], [[0, 11]]),
                              ([19], [[0, 19], [1, 11]])]:
            roads = [(0, 1, [5, 5, 1])]
            if backup:
                roads.append((0, 1, backup))
            case = Case(2, [0, 1], roads)
            self.assertEqual(self.enumerate(case, 0), [first, [[0, 11]]])
            e = next(i for i, (_, _, ids) in enumerate(case.chains) if len(ids) == 3)
            paid = self.enumerate(Case(2, [0, 1], roads), 0, [(e, 2, 1)])
            self.assertEqual(paid, [[[0, 11]], [[0, 11]]])

    def test_interior_hole_and_no_reversal(self):
        for widths, span, expected in [([6, 9, 6], 20, 2), ([6, 9, 6], 21, 1),
                                       ([1, 26, 1], 25, 2)]:
            d = sum(widths) + 1
            case = Case(2, [0, 1], [(0, 1, [(1, 1), *widths]), (1, 0, [2*d+1])])
            e = next(i for i, (_, _, ids) in enumerate(case.chains) if len(ids) == 4)
            curve, _ = self.enumerate(case, span, [(e, 2, 1)])
            self.assertEqual(curve, [[expected, d]])

    def test_all_paid_masks(self):
        roads = [(0, 1, [(1, 1), 6, 9, 6, 1]), (0, 1, [47])]
        for positions in subsets(range(5)):
            case = Case(2, [0, 1], roads)
            e = next(i for i, (_, _, ids) in enumerate(case.chains) if len(ids) == 5)
            self.enumerate(case, 15, [(e, i, 1) for i in positions])

    def test_mixed_maps(self):
        rng = random.Random(7194)
        for iteration in range(32):
            roads = []
            for u, v in [(0, 1), (1, 2), (2, 0), (1, 0)]:
                steps = [(rng.randint(1, 14), rng.choice([1, 3]))
                         for _ in range(rng.randint(1, 2))]
                roads.append((u, v, steps))
            case = Case(3, [0, 1, 2], roads, seed=iteration)
            chosen = [(e, i, 1) for e, (_, _, ids) in enumerate(case.chains)
                      for i in range(len(ids)) if rng.randrange(4) == 0]
            self.enumerate(case, rng.choice([0, 10, 18, -1]), chosen)

    def test_streaming_replay(self):
        # Exercise the production format including 61 distinct sites.
        roads = [(0, 1, [5, 5, 1]), (0, 1, [19])]
        roads.extend((0, v, [100]) for v in range(2, 61))
        case = Case(61, range(61), roads)
        case.export(self.work)
        (self.work / 'vertices.txt').write_text(line(*range(61)))
        cmd = [self.audit, self.work / 'service.txt', self.work / 'vertices.txt',
               self.work / 'raw.txt']
        start = header(1, [], 2)
        scores = self.run_forward('score', start)
        table = list(map(json.loads, scores.splitlines()))
        text = start + ''.join(line(s, t, d, len(c), *(v for p in c for v in p))
                               for s, t, d, c in table)
        proof = self.run_forward('prove', text)
        self.assertIn('37 56 11 2\n0 19', proof)
        receipt = subprocess.run(cmd, text=True, input=proof, capture_output=True)
        self.assertEqual(receipt.returncode, 0, receipt.stderr)
        self.assertEqual(json.loads(receipt.stdout)['trips'], 3660)

        for bad in [text + '0', text[:-20], text.replace('37 56', '56 37', 1),
                    text.replace('11 2 0 19 1 11', '11 2 0 19 2 11', 1),
                    text.replace('11 2 0 19 1 11', '11 1 0 19', 1)]:
            self.assertNotEqual(bad, text)
            self.run_forward('prove', bad, False)
        lines = proof.splitlines()
        i = lines.index('37 56 11 2')
        omitted = lines[:i] + ['37 56 11 1', lines[i+1]] + lines[i+3:]
        bad_cover = lines.copy()
        payment = bad_cover[i+2].split()
        payment[2] = '0'
        bad_cover[i+2] = ' '.join(payment)
        for altered in [proof + 'extra', proof[:-20], '\n'.join(omitted), '\n'.join(bad_cover),
                        proof.replace('37 56', '56 37', 1)]:
            p = subprocess.run(cmd, text=True, input=altered, capture_output=True)
            self.assertNotEqual(p.returncode, 0)


if __name__ == '__main__':
    unittest.main()
