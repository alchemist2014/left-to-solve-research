"""Upper and lower witnesses on a small reversible corridor with one-way exits."""
from copy import deepcopy
from itertools import product
from pathlib import Path
import subprocess
import tempfile
import unittest

from experiments.shared_audit.bounds import geometry
from experiments.shared_audit.raw_cases import Case
from experiments.shared_audit.verify import _run
from experiments.staged_audit.replay import compile_cpp
from experiments.staged_audit.common import (increment, claims, witness, validate_receipt,
                                              inspect_tree, endpoints)


def sample():
    # s, p, t, q, u, v. Expensive return links keep the other pairs connected.
    roads = [(4, 5, [12500] * 3)]
    for u, v, w in ((0, 4, 1), (1, 5, 1), (5, 2, 1), (4, 3, 1),
                    (0, 2, 11), (1, 3, 11), (2, 1, 100), (3, 0, 100)):
        roads.append((u, v, [(12500 * w, 1)]))
    return Case(6, range(4), roads)


def fixture():
    c = sample()
    ids = {(u, v): i for i, (u, v, _) in enumerate(c.chains)}
    central = ids[4, 5]
    a, b = ids[2, 5], ids[3, 4]
    pairs = [(37, 75), (56, 94)]
    return c, central, a, b, pairs


class CommonTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        root = Path(tmp.name)
        cls.case, cls.mid, cls.a, cls.b, cls.pairs = fixture()
        cls.case.export(root)
        cls.index = root / 'index.txt'
        cls.prices = root / 'prices'
        cls.branch = root / 'branch'
        compile_cpp('shared_audit/prices.cpp', cls.prices)
        compile_cpp('staged_audit/branch.cpp', cls.branch)
        cls.lengths, cls.arcs = geometry(cls.index)

    def test_raw_enumeration(self):
        raw = self.case.truth()
        needed = [list(raw[key][1].values()) for key in self.pairs]
        offers = list(self.case.reports(25000))
        cheapest = {}
        for checks, paid in offers:
            both = tuple(min(req & ~paid for req in one) for one in needed)
            if both not in cheapest:
                cheapest[both] = min(len(checks), 5)
            cheapest[both] = min(cheapest[both], len(checks))
        self.assertTrue(all(len(x) == 1 for x in needed))
        def cover(need):
            return min(len(c) for c, paid in offers if not need & ~paid)

        asks = {k: max(map(cover, k)) for k in cheapest}
        result = [min(cost for k, cost in cheapest.items() if asks[k] <= b) for b in range(4)]
        self.assertEqual(result, [4, 2, 1, 0])

    def test_interval_price(self):
        self.assertEqual(increment([5, 3, 9, 4], 8), [1, 3, 4])
        self.assertEqual(increment([4, 9, 3, 5], 8), [1, 2, 3])
        # Exhaust all partitions into consecutive legal intervals.
        for size in range(1, 6):
            for w in product((1, 2, 4), repeat=size):
                prices = [0]
                for k in range(1, size+1):
                    cuts = []
                    for bits in product((0, 1), repeat=k-1):
                        edges = [0, *(i+1 for i, cut in enumerate(bits) if cut), k]
                        if all(b == a+1 or sum(w[a:b]) <= 3 for a, b in zip(edges, edges[1:])):
                            cuts.append(len(edges) - 1)
                    prices.append(min(cuts))
                self.assertEqual(increment(w, 3), [i for i in range(1, size+1)
                                                   if prices[i] > prices[i-1]])

    def test_chain_rates(self):
        for r in [2, 1]:
            record = {'budget': 1, 'span': 25000,
                      'pack': [[s, t, 2+r, [[self.mid, 1], [e, r]]]
                               for (s, t), e in zip(self.pairs, (self.a, self.b))]}
            params = self.lengths, self.arcs, self.case.sites
            text, size, rows, den = claims(record, *params)
            receipt = _run(self.prices, self.index, text)
            self.assertEqual(receipt['claims'], 2)
            self.assertEqual(receipt['entries'], size)
            self.assertEqual(rows, [(2+r, r)] * 2)
            self.assertEqual(den, 2)
            bad = deepcopy(record)
            bad['pack'][0][2] += 1
            with self.assertRaises(ValueError):
                _run(self.prices, self.index, claims(bad, *params)[0])
            with self.assertRaises(ValueError):
                claims(record | {'pack': record['pack'] * 2}, *params)

    def test_conditional_tolls(self):
        for budget, goal, flat, quote in [(1, 2, 2, 4), (2, 1, 1, 3)]:
            for free in (0, budget):
                block = dict(hold=sorted([self.mid, self.a, self.b]), den=2,
                             terms=[[*key, quote - free*flat, 0,
                                     [[self.mid, 0, 1], [self.mid, 1, 1], [e, 0, flat]]]
                                    for key, e in zip(self.pairs, (self.a, self.b))])
                root = {'split': [*self.pairs[0], self.mid, 1], '0': block, '1': deepcopy(block)}
                data = dict(budget=budget, goal=goal, free=free, root=root)
                args = self.case.sites, self.lengths, len(self.case.rows)
                text, detail = inspect_tree(data, *args)
                self.assertEqual(detail['lower'], goal)
                self.assertEqual(detail['leaves'], 2)
                self.assertEqual(_run(self.branch, self.index, text)['claims'], 4)
                bad = deepcopy(data)
                bad['root']['1']['terms'][0][2] += 1
                with self.assertRaises(ValueError):
                    _run(self.branch, self.index, inspect_tree(bad, *args)[0])
                for field, value in [('goal', goal+1), ('free', True), ('budget', 1.0)]:
                    with self.assertRaises(ValueError):
                        inspect_tree(data | {field: value}, *args)
                for mode in ('missing', 'toll', 'trip', 'unpriced', 'invalid'):
                    altered = deepcopy(data)
                    leaf = altered['root']['0']
                    if mode == 'missing':
                        del altered['root']['0']
                    elif mode == 'toll':
                        toll = leaf['terms'][0][4]
                        toll.append(toll[0])
                    elif mode == 'trip':
                        leaf['terms'].append(leaf['terms'][0])
                    elif mode == 'invalid':
                        leaf['terms'][1][4][1][1] = 999
                    else:
                        leaf['terms'][0][3] = 5
                    with self.assertRaises(ValueError):
                        inspect_tree(altered, *args)

    def test_mixed_conditional_discounts(self):
        # Eight reports are necessary along the only competitive path.
        # The last eight tails cannot return to the start after a failure.
        case = Case(2, [0, 1], [(0, 1, [(30000, 1)] * 9),
                                (0, 1, [(540001, 1)]), (1, 0, [(700000, 1)])])
        self.assertEqual(next(iter(case.truth()[37, 56][1].values())).bit_count(), 8)
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            case.export(folder)
            index = folder / 'index.txt'
            lengths, _ = geometry(index)
            e = next(i for i, w in enumerate(lengths) if len(w) == 9)
            args = case.sites, lengths, len(case.rows)
            weights = [1, 12, 4, 5, 8, 10, 2, 6]
            rates = [[e, j, z] for j, z in enumerate(weights)]
            def leaf(price):
                return dict(den=12, hold=[e], terms=[[37, 56, price, 0, rates]])
            root = {'split': [37, 56, e, 7], '0': leaf(18) | {'free': 3}, '1': leaf(12)}
            data = dict(goal=1, budget=4, free=4, root=root)
            request, details = inspect_tree(data, *args)
            self.assertEqual(details['fractions'], [[6, 12], [12, 12]])
            self.assertEqual(_run(self.branch, index, request)['claims'], 2)
            for free in range(5):
                price = sum(sorted(weights)[:8-free])
                valid = leaf(price) | dict(free=free)
                record = dict(goal=1, budget=max(free, 1), root=valid)
                self.assertEqual(_run(self.branch, index, inspect_tree(record, *args)[0])['claims'], 1)
                valid['terms'][0][2] += 1
                with self.assertRaises(ValueError):
                    _run(self.branch, index, inspect_tree(record, *args)[0])
            for budget, free in [(1, 2), (5, 5), (4, -1), (4, True), (4, 4.0)]:
                with self.assertRaises(ValueError):
                    inspect_tree(dict(goal=1, budget=budget, root=leaf(100) | dict(free=free)),
                                 *args)

    def test_sparse_witness(self):
        prior = [[2, 1, 0, [1, 3]], [1, 2, 2, [3, 2]]]
        case = [1, 2, 8, 10, [[3, 1, 1]], [3, 2]]
        p = {1: dict(budget=1, span=25000, plan=[[7, 0, 3]], cases=[case]),
             2: dict(budget=2, span=25000, plan=[], cases=[])}
        data = witness(prior, p)
        self.assertIn('1 1 2 8 10 1 3 1 1 2 3 2\n', data)
        for cases in ([], [case, case], [[2, 1, *case[2:]]], [[1, 2, 8.0, *case[3:]]]):
            with self.assertRaises(ValueError):
                witness(prior, {1: p[1] | {'cases': cases}, 2: p[2]})
        s = dict(trips=2, maximum=2, plans=[[1, 1, 1, 1], [2, 0, 0, 0]], overrides=1)
        self.assertEqual(validate_receipt(s, p, 2, 2), {1: 1, 2: 0})
        for altered in [dict(trips=3), dict(plans=s['plans'][:1]*2), dict(overrides=0)]:
            with self.assertRaises(ValueError):
                validate_receipt(s | altered, p, 2, 2)

    def test_inferred_bounds(self):
        self.assertEqual(endpoints([4, 1, 1, 0], [4, 4, 1, 0]),
                         [[4, 4], [2, 3], [1, 1], [0, 0]])
        with self.assertRaises(ValueError):
            endpoints([4, 4, 0, 0], [4, 4, 1, 0])


if __name__ == '__main__':
    unittest.main()
