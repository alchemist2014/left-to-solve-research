"""Both cut enumerators must reproduce direct physical segment deletions."""
from itertools import permutations, product
import os
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory
import unittest

from tests.test_access_oracle import Physical, chains, tiny_panels


ROOT = Path(__file__).resolve().parents[1]


def compact(sites, roads, expected):
    n = 1 + max(x for u, v, _ in roads for x in (u, v))
    rows = [(n, len(roads), len(sites)), *sites.items()]
    for u, v, steps in roads:
        mask = 3
        for _, _, flag in steps:
            mask &= flag
        rows.append((u, v, mask))
    # Permute the hints, including ID order, independently of canonical output.
    for s, t, ns, _, *ids in reversed(expected):
        rows.append((s, t, ns, *reversed(ids[:ns])))
    return ''.join(' '.join(map(str, row)) + '\n' for row in rows)


class Cuts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.binaries = {}
        for kind in ('access', 'access_audit'):
            command = os.environ.get('CTP_' + kind.upper())
            if not command:
                command = Path(tmp.name) / kind
                source = ROOT / 'experiments' / kind / 'cuts.cpp'
                subprocess.run(['g++', '-std=c++17', '-DNDEBUG', '-O2', '-Wall', '-Wextra',
                                '-Wpedantic', source, '-o', command], check=True)
            cls.binaries[kind] = command

    def check_rows(self, data, expected, *, audit_only=False):
        for kind, command in self.binaries.items():
            if audit_only and kind != 'access_audit':
                continue
            with self.subTest(kind=kind):
                result = subprocess.run([command], input=data, text=True,
                                        capture_output=True, timeout=10)
                self.assertEqual(result.returncode, 0, result.stderr)
                rows = [tuple(map(int, row.split())) for row in result.stdout.splitlines()]
                self.assertEqual(rows, expected)

    def reject(self, data, *, primary_only=False):
        for kind, command in self.binaries.items():
            if primary_only and kind != 'access':
                continue
            with self.subTest(kind=kind, data=data):
                result = subprocess.run([command], input=data, text=True,
                                        capture_output=True, timeout=10)
                self.assertGreater(result.returncode, 0)

    def compare(self, sites, roads):
        panel = Physical(roads, sites)
        single, double = panel.labels()
        rows = []
        for i, (s, t) in enumerate(panel.trips):
            a = sorted(e for e, losses in single.items() if losses & (1 << i))
            b = sorted(pair for pair, losses in double.items() if losses & (1 << i))
            rows.append((s, t, len(a), len(b), *a, *(e for pair in b for e in pair)))
        self.check_rows(compact(sites, roads, rows), rows)

    @unittest.skipUnless(Path('/dev/full').exists(), 'requires a stream refusing buffered writes')
    def test_buffered_output_error(self):
        data = '2 1 2\n0 0\n1 1\n0 1 3\n0 1 1 0\n1 0 1 0\n'
        for kind, command in self.binaries.items():
            with self.subTest(kind=kind), open('/dev/full', 'wb') as bad:
                proc = subprocess.run([command], input=data, text=True, stdout=bad,
                                      stderr=subprocess.PIPE, timeout=10)
                self.assertGreater(proc.returncode, 0)
                self.assertIn('output error', proc.stderr)

    def test_bridge_before_parallel_links(self):
        data = '3 3 2\n11 0\n20 2\n0 1 3\n1 2 3\n1 2 3\n11 20 1 0\n20 11 1 0\n'
        expected = [(11, 20, 1, 1, 0, 1, 2), (20, 11, 1, 1, 0, 1, 2)]
        self.check_rows(data, expected)
        for hint in ('0', '1 1', '2 0 2'):
            wrong = data.replace('11 20 1 0', '11 20 ' + hint)
            self.reject(wrong, primary_only=True)
            self.check_rows(wrong, expected, audit_only=True)

    def test_mixed_physical_chains(self):
        for sites, roads in tiny_panels():
            with self.subTest(roads=roads):
                self.compare(sites, roads)

    def test_second_augmentation_must_cancel_a_step(self):
        # The unique shortest path 0,1,2,3 uses the middle step in the wrong
        # direction for the second augmentation. Two disjoint paths still exist.
        roads = chains((0, 1, 1), (1, 2, 1), (2, 3, 1), (0, 4, 1), (4, 5, 1),
                       (5, 2, 1), (1, 6, 1), (6, 7, 1), (7, 3, 1), (3, 0, 1))
        self.compare({82: 3, 61: 0}, roads)

    def test_all_orientations_with_a_parallel_link(self):
        sites = {72: 2, 18: 1, 41: 0}
        endpoints = [(0, 1), (1, 2), (2, 0), (0, 1)]
        for flags in product(range(4), repeat=len(endpoints)):
            roads = chains(*[(u, v, mask) for (u, v), mask in zip(endpoints, flags)])
            if Physical(roads, sites, 0).outputs[frozenset()]:
                continue
            with self.subTest(flags=flags):
                self.compare(sites, roads)

    def test_seeded_mixed_networks(self):
        rng = Random(246403)
        for case in range(60):
            n = rng.randint(2, 8)
            r = rng.randint(2, n)
            sites = dict(zip(rng.sample(range(10, 500), r), range(r)))
            # Keep the sites reachable, but permit other vertices to be isolated.
            specs = [(x, (x + 1) % r, rng.choice([1, 3])) for x in range(r)]
            for _ in range(rng.randrange(10)):
                u, v = rng.sample(range(n), 2)
                specs.append((u, v, *rng.choices([1, 2, 3], k=rng.randint(1, 3))))
            rng.shuffle(specs)
            with self.subTest(case=case, specs=specs):
                self.compare(sites, chains(*specs))

    def test_last_bit_of_terminal_mask(self):
        # Directed ring with one duplicated step. Its two copies are a minimal
        # pair for precisely those trips whose route crosses from 0 to 1.
        n = 64
        sites = {100 + i: i for i in range(n)}
        roads = chains(*[(i, (i + 1) % n, 1) for i in range(n)], (0, 1, 1))
        rows = []
        for s, t in permutations(sites, 2):
            route = {(s - 100 + j) % n for j in range((t - s) % n)}
            a = sorted(route - {0})
            b = (0, n) if 0 in route else ()
            rows.append((s, t, len(a), int(bool(b)), *a, *b))
        self.check_rows(compact(sites, roads, rows), rows)

    def test_clear_disconnection_rejected(self):
        for mask in (0, 1, 2):
            self.reject(f'2 1 2\n10 0\n20 1\n0 1 {mask}\n10 20 0\n20 10 0\n')

    def test_malformed_records_rejected_by_both(self):
        valid = '3 2 2\n10 0\n20 2\n0 1 3\n1 2 3\n10 20 2 0 1\n20 10 2 1 0\n'
        self.check_rows(valid, [(10, 20, 2, 0, 0, 1), (20, 10, 2, 0, 0, 1)])
        for line, variants in [
            ('3 2 2', ('3 -1 2', '3 2 1', '1 2 2', '65 2 65', '2147483648 2 2',
                       '10000001 2 2', '3 10000001 2')),
            ('20 2', ('10 2', '20 0', '20 -1', '20 3', '-1 2')),
            ('0 1 3', ('0 1 -1', '0 1 4', '0 3 3', '1 1 3', '-1 1 3', '3 1 3', '0 -1 3')),
            ('10 20 2 0 1', ('10 10 0', '10 21 0', '21 20 0', '20 10 0', '10 20 -1',
                             '10 20 2 0 0', '10 20 1 2', '10 20 1 -1', '10 20 3 0 1 2')),
        ]:
            for replacement in variants:
                self.reject(valid.replace(line, replacement, 1))
        for bad in ('', valid[:-2], valid + 'x', valid + '0', valid.split('20 10')[0]):
            self.reject(bad)
