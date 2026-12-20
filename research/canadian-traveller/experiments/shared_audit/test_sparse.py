"""Try to break compressed price certificates by enumerating all routes."""
from itertools import chain
import json
import os
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory
import unittest

from .bounds import cover
from .raw_cases import line
from .test_price_paths import BINARY, SERVICE, cases, events


def trials(case, rng):
    for cap in (0, 4, 10, 30, -1):
        yield line('G', cap, *(row[2] for row in case.rows)), len(case.rows)
        locked = {e for e in range(len(case.chains)) if rng.getrandbits(1)}
        yield line('L', len(locked), *sorted(locked)), len(locked)
        for (s, t), (_, paths) in case.truth().items():
            values = {}
            base = []
            for a, ids in enumerate(case.arcs):
                lengths = [case.rows[q][2] for q in ids]
                cumulative = 0
                for k in range(1, len(ids)+1):
                    if rng.getrandbits(1):
                        extra = rng.randint(1, 257)
                        base.append([a, k, extra])
                        cumulative += extra
                    marked = set(range(len(ids)-k, len(ids)))
                    n = 0 if case.link[ids[0]] in locked else cover(lengths, marked, cap)
                    values[a, k] = cumulative + 111*n
            options = {}
            for (cm, path), needed in paths.items():
                active = events(case, s, path, needed)
                cost = sum(values[a, k] for a, k in active)
                options.setdefault((cost, cm), []).append(active)
            yield line('M', s, t, 111, len(base), *chain.from_iterable(base)), (s,t,options,values)


@unittest.skipUnless(SERVICE and BINARY, 'set CTP_SHARED and CTP_SHARED_PRICES')
class Sparse(unittest.TestCase):
    def exercise(self, case, folder, rng):
        case.export(folder)
        tasks = list(trials(case, rng))
        actual = subprocess.run([SERVICE, folder/'service.txt'], input=''.join(x for x, _ in tasks),
                                text=True, capture_output=True, timeout=30)
        self.assertEqual(actual.returncode, 0, actual.stderr)
        claims = []
        for answer, (_, expected) in zip(actual.stdout.splitlines(), tasks, strict=True):
            result = json.loads(answer)
            if isinstance(expected, int):
                self.assertEqual(result, expected)
                continue
            s, t, options, values = expected
            cost, cm, active, compact = result
            self.assertEqual((cost, cm), min(options))
            self.assertIn(active, options[cost, cm])
            for (a, r), value in values.items():
                self.assertLessEqual(sum(w for b, q, w in compact if b == a and q <= r), value)
            claims.append(line('W', s, t, cost, len(compact), *chain.from_iterable(compact)))
        audit = subprocess.run([BINARY, folder/'index.txt'], input=''.join(claims),
                               text=True, capture_output=True, timeout=30)
        self.assertEqual(audit.returncode, 0, audit.stderr)
        self.assertEqual(json.loads(audit.stdout)['claims'], len(claims))
        return len(claims)

    def test_sparse_minima(self):
        rng = random.Random(805310)
        count = 0
        for case in cases(rng):
            with TemporaryDirectory() as tmp:
                count += self.exercise(case, Path(tmp), rng)
        print('Sparse price projections', count, flush=True)


if __name__ == '__main__':
    unittest.main()
