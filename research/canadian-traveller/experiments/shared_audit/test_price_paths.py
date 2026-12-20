"""Cross-check both integer pricers with independently enumerated raw routes."""
from itertools import chain
import json
import os
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory
import unittest

from .raw_cases import Case, line, mask
from .test_exhaustive import sharing, two_routes


SERVICE = os.environ.get('CTP_SHARED')
BINARY = os.environ.get('CTP_SHARED_PRICES')


def events(case, s, path, needed):
    """Map raw-world violations to paid tiers on this route."""
    x = case.sites[s]
    result = []
    for e in path:
        u, v, ids = case.chains[e]
        amount = (mask(ids) & needed).bit_count()
        if amount:
            result.append([case.arc_at[e, x], amount])
        x = v if x == u else u
    return result


def sample(case, rng):
    levels = [(a, k) for a, ids in enumerate(case.arcs) for k in range(1, len(ids)+1)]
    for (s, t), (_, paths) in case.truth().items():
        required = {route: events(case, s, route[1], needed) for route, needed in paths.items()}
        for trial in range(12):
            bias = trial % 3
            toll = {key: rng.randint(1, 9107) for key in levels if rng.getrandbits(1)}
            charges = {key: toll.get(key, 0)+bias for key in levels if bias or key in toll}
            ranked = {}
            for (cm, path), triggered in required.items():
                price = sum(charges.get((a, k), 0) for a, q in triggered for k in range(1, q+1))
                ranked[price, cm, path] = triggered
            expected = min(ranked)[:2]
            goods = [(a, k, value) for (a, k), value in toll.items()]
            rng.shuffle(goods)
            converted = [(a, k, value) for (a, k), value in charges.items()]
            rng.shuffle(converted)
            yield (line('W', s, t, bias, len(goods), *chain.from_iterable(goods)),
                   line('W', s, t, expected[0], len(converted), *chain.from_iterable(converted)),
                   expected, ranked)


def cases(rng):
    yield two_routes([8, 1, 1], [6, 3, 6])
    yield two_routes([7, 1, 2], [6, 2, 6])
    yield sharing(15)
    yield Case(3, [0, 1, 2], [(0, 1, [4, 7]), (1, 2, [2, (3, 1), 5]),
                              (1, 2, [6, 11]), (2, 1, [(4, 1)])])
    for seed in range(14):
        links = []
        for u, v in ((0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (0, 3), (3, 1), (1, 2)):
            steps = [(rng.randint(1, 32), rng.choice((1, 3))) for _ in range(rng.randint(1, 3))]
            links.append((u, v, steps))
        yield Case(4, [0, 1, 2, 3], links, seed)


@unittest.skipUnless(BINARY and SERVICE, 'set CTP_SHARED_PRICES and CTP_SHARED')
class PricePaths(unittest.TestCase):
    def test_every_route_and_weight(self):
        rng = random.Random(41752)
        counts = 0
        for case in cases(rng):
            with TemporaryDirectory() as tmp:
                case.export(Path(tmp))
                rows = list(sample(case, rng))
                replies = []
                for i, (exe, name) in enumerate(((SERVICE, 'service.txt'), (BINARY, 'index.txt'))):
                    result = subprocess.run([exe, Path(tmp)/name], input=''.join(r[i] for r in rows),
                                            text=True, capture_output=True, timeout=20)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    replies.append([json.loads(line) for line in result.stdout.splitlines()])
                self.assertEqual(replies[1][0]['claims'], len(rows))
                for row, (value, cm, terms, path) in zip(rows, replies[0], strict=True):
                    self.assertEqual((value, cm), row[2])
                    self.assertEqual(terms, row[3][value, cm, tuple(path)])
                counts += len(rows)
        print('Raw priced demands', counts, flush=True)


if __name__ == '__main__':
    unittest.main()
