"""Exercise the forward C++ toll checker without any Puerto Rico inputs."""

from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from experiments.shared_audit.raw_cases import Case
from experiments.shared_audit.verify import _run
from experiments.staged_audit.forward_check import Batch
from experiments.staged_audit.replay import compile_cpp


class ForwardPriceTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.folder = Path(tmp.name)
        cls.binary = cls.folder / 'test-prices'
        cls.index = cls.folder / 'index.txt'
        compile_cpp('staged_audit/forward_prices.cpp', cls.binary)

    def run_claim(self, batch):
        return _run(self.binary, self.index, batch.text.getvalue())

    def test_boundary(self):
        # Only the short chain is admissible. Its last four positions cannot
        # return past the first one-way step. The reverse trip uses a different
        # chain. Shuffling changes the stored segment and traversal numbers.
        for source in (0, 1):
            dest = 1 - source
            case = Case(2, [source, dest], [
                (source, dest, [(1, 1), 12500, 12500, 25001, 22000]),
                (source, dest, [144005]),
            ], seed=903+source)
            case.export(self.folder)
            e = next(k for k, (_, _, ids) in enumerate(case.chains) if len(ids) == 5)
            arc = case.arc_at[e, source]
            _, answers = case.truth()[37, 56]
            self.assertEqual(len(answers), 1)
            self.assertEqual(next(iter(answers.values())).bit_count(), 4)
            # At 250 m, two positions fit exactly and the long singleton
            # cannot join either neighbour. Physical tolls can price each.
            for physical, key, rates in [(True, arc, (11, 7, 4, 8)),
                                         (False, e, (11, 7, 4))]:
                for free in range(1 if physical else 3):
                    minimum = sum(rates) - max(sum(g) for g in combinations(rates, free))
                    for offset in (0, 1):
                        batch = Batch()
                        batch.start('boundary', [key], physical=physical)
                        batch.claim(free, 37, 56, minimum+offset, 0, free,
                                    [] if physical else [[e, 2, 1], [e, 3, 0]],
                                    [[key, j, z] for j, z in enumerate(rates)])
                        if not physical:
                            # No compulsory depth. The search must discover
                            # the three charged levels on its own.
                            direct = Batch()
                            direct.start('without-splits', [e])
                            direct.claim(free, 37, 56, minimum+offset, 0, free, [],
                                         [[e, j, z] for j, z in enumerate(rates)])
                            if offset:
                                with self.assertRaisesRegex(ValueError, f'cheaper cost {minimum}'):
                                    self.run_claim(direct)
                            else:
                                self.assertEqual(self.run_claim(direct)['conditional'], 0)
                        if offset:
                            with self.assertRaisesRegex(ValueError, f'cheaper cost {minimum}'):
                                self.run_claim(batch)
                        else:
                            r = self.run_claim(batch)
                            self.assertEqual((r['records'], r['claims'], r['entries']),
                                             (1, 1, len(rates)))
                            self.assertEqual((r['conditional'], r['waivers']),
                                             (int(not physical), int(free > 0)))

    def test_equal_arrival_and_alternative(self):
        # The first link on a reversible two-step approach makes recovery
        # possible at equality. Two more centimetres trigger a physical toll.
        for first in (50, 51):
            case = Case(2, [0, 1], [(0, 1, [first, 10]), (0, 1, [(1, 1), 99])])
            case.export(self.folder)
            optimum = min(amount.bit_count() for amount in case.truth()[37, 56][1].values())
            self.assertEqual(optimum, first - 50)
            batch = Batch()
            batch.start('equality', [])
            if optimum:
                batch.claim(0, 37, 56, optimum, 1, 0, [], [])
                self.assertEqual(self.run_claim(batch)['claims'], 1)
            batch.claim(0, 37, 56, optimum + 1, 1, 0, [], [])
            with self.assertRaisesRegex(ValueError, f'cheaper cost {optimum}'):
                self.run_claim(batch)
