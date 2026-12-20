"""Exercise the study's route master and verify its results from raw fixtures."""
from importlib.util import find_spec
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from .bounds import geometry
from .prices import verify
from .raw_cases import Case, mask
from .test_exhaustive import sharing, two_routes
from .test_price_paths import BINARY, SERVICE, events


def trials():
    yield two_routes([8, 1, 1], [6, 3, 6])
    yield two_routes([7, 1, 2], [6, 2, 6])
    yield two_routes([80000, 5000, 5000], [54000, 15000, 21000])
    yield two_routes([80000, 5001, 5000], [54000, 15001, 21000])
    yield Case(3, [0, 1, 2], [(0, 1, [4, 7]), (1, 2, [2, (3, 1), 5]),
                              (1, 2, [6, 11]), (2, 1, [(4, 1)])])
    for price in (10, 15, 16):
        yield sharing(price)


def feasible(truth, paid):
    return all(any(not (need & ~paid) for need in routes.values())
               for _, routes in truth.values())


@unittest.skipUnless(BINARY and SERVICE and find_spec('scipy'), 'requires SciPy and both pricers')
class Integration(unittest.TestCase):
    def _run(self, case, tmp):
        from experiments.shared.columns import Program, pricing
        from experiments.shared.model import Map, RULES
        from experiments.shared.search import Pool

        case.export(tmp)
        truth = case.truth()
        levels = {}
        for (s, t), (_, candidates) in truth.items():
            ordered = sorted(candidates, key=lambda k: (candidates[k].bit_count(), k))
            levels[s, t] = [events(case, s, key[1], candidates[key]) for key in ordered]
        index = tmp/'index.txt'
        lengths, arcs = geometry(index)
        table = Map([ids for _, _, ids in case.chains], arcs,
                    [r[2] for r in case.rows], tuple(case.sites))
        seed = {i: [choices[0]] for i, choices in levels.items()}
        with Pool(SERVICE, tmp/'service.txt', case.sites, 1) as pool:
            for rule, cap in RULES.items():
                expected = min(len(reports) for reports, paid in case.reports(-1 if cap is None else cap)
                               if feasible(truth, paid))
                certificate = pricing(pool, table, cap, seed, biases=(1000, 0))
                stored = json.loads(json.dumps(certificate.proof))
                stats = verify(BINARY, index, table.sites, lengths, arcs, rule, stored)
                self.assertEqual(stats['lower'], certificate.best)
                self.assertEqual(stats['lower'], expected)
                plan = Program(table, cap, certificate.book).integer()
                self.assertEqual(len(plan), expected)
                self.assertTrue(feasible(truth, mask(table.ids(plan, cap))))

                self._extra(pool, table, rule, cap, truth, seed, index, lengths, expected)

    def _extra(self, pool, table, rule, cap, truth, seed, index, lengths, expected):
        from experiments.shared.columns import clip, complete
        from experiments.shared.panel import catalogue, panel, recover

        paths = [(s, t, path) for (s, t), (_, routes) in truth.items() for _, path in routes]
        book = catalogue(pool, paths, set(truth))
        plan, _ = recover(pool, table, cap, book, {next(iter(truth))})
        covered = mask(table.ids(plan, cap))
        self.assertEqual(len(plan), expected)
        for s, t, direct, clear, path in panel(pool, table, cap, plan)['trips']:
            optimum, routes = truth[s, t]
            self.assertEqual(direct, optimum)
            self.assertFalse(routes[clear, tuple(path)] & ~covered)
            self.assertEqual(clear, min(cm for (cm, _), need in routes.items() if not (need & ~covered)))

        pool.prepare(table.cm, cap)
        result = complete(pool, table, cap, seed, rounds=8)
        proof = json.loads(json.dumps(result.proof))
        stats = verify(BINARY, index, table.sites, lengths, table.arcs, rule, proof)
        self.assertEqual(result.best, stats['lower'])
        self.assertLessEqual(result.best, expected)
        # Overload chains while keeping every input trip price exactly valid.
        for row in proof['claims']:
            row[2] *= 31
            for term in row[3]:
                term[2] *= 31
        clipped = json.loads(json.dumps(clip(pool, table, cap, proof)))
        stats = verify(BINARY, index, table.sites, lengths, table.arcs, rule, clipped)
        self.assertEqual(stats['penalty'], 0)
        self.assertLessEqual(stats['lower'], expected)

    def test_universal_list_lower_and_upper(self):
        for i, case in enumerate(trials()):
            with self.subTest(index=i), TemporaryDirectory() as folder:
                self._run(case, Path(folder))


if __name__ == '__main__':
    unittest.main()
