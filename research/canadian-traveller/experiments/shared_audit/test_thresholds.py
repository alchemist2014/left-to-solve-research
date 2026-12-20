"""Exhaustive branch feasibility and revenue under whole-suffix tests."""
from itertools import combinations, product
from random import Random
import unittest

from .thresholds import chain_maximum, restricted_penalty, analyze


def exact(lengths, cap):
    n = len(lengths)
    spans = [sum(1 << k for k in range(i, j)) for i, j in combinations(range(n+1), 2)
             if cap == -1 or i+1 == j or sum(lengths[i:j]) <= cap]
    best = {}
    for chosen in range(1 << len(spans)):
        covered = 0
        for i, report in enumerate(spans):
            if chosen >> i & 1:
                covered |= report
        f = next((i for i in range(n) if not (covered >> (n-1-i)) & 1), n)
        r = next((i for i in range(n) if not (covered >> i) & 1), n)
        best[f, r] = min(best.get((f, r), n+1), chosen.bit_count())
    return best


class Thresholds(unittest.TestCase):
    def test_every_box(self):
        rng = Random(907)
        for lengths in ((8,), (3, 4), (8, 1, 1), (1, 5, 1, 2)):
            n = len(lengths)
            bounds = list(combinations(range(n+2), 2))
            for cap in (0, 3, 7, 9, -1):
                prices = exact(lengths, cap)
                terms = [(a, q, rng.randint(1, 10)) for a in (0, 1)
                         for q in range(1, n+1) if rng.getrandbits(1)]
                for (f, f1), (r, r1) in product(bounds, repeat=2):
                    actual = chain_maximum(lengths, terms, 7, cap, (f, r), (f1-1, r1-1))
                    expected = max((sum(w for a, j, w in terms if j <= pair[a])-7*cost
                                    for pair, cost in prices.items()
                                    if f <= pair[0] < f1 and r <= pair[1] < r1), default=None)
                    self.assertEqual(actual, expected)

    def test_forced_chain_cost_and_deficient_toll(self):
        lengths = [[3, 1, 3], [2]]
        arcs = [(0, 0), (0, 1), (1, 0)]
        self.assertEqual(restricted_penalty(lengths, arcs, {}, 10, 0, [(0, 2, True)]), -20)
        self.assertEqual(restricted_penalty(lengths, arcs, {(0, 2): 5000}, 10, 0,
                                            [(0, 2, False), (2, 1, True)]), -10)
        self.assertIsNone(restricted_penalty(lengths, arcs, {}, 10, 0,
                                            [(0, 2, True), (1, 1, True), (0, 3, False)]))
        self.assertEqual(restricted_penalty(lengths, arcs, {}, 10, -1,
                                            [(0, 1, True), (1, 1, True), (0, 3, False)]), -20)

    def test_k4(self):
        def proof(edges, den):
            claims = [[i, j, 1, [[i, 1, 1], [j, 1, 1]]] for i, j in edges]
            return dict(den=den, claims=claims)
        deficient = proof([(0, 1), (0, 2), (0, 3)], 1)
        paid = proof([(1, 2), (1, 3), (2, 3)], 2)
        args = list(range(4)), [[1]]*4, [(i, 0) for i in range(4)], 0
        root = ['split', 0, 1, deficient, paid]
        _, info = analyze(root, *args)
        self.assertEqual(info['lower'], 3)
        self.assertEqual(info['leaves'], 2)
        self.assertEqual(info['claims'], 6)
        saved = {'tree': ['split', 0, 1, ['use', 1], ['use', 0]], 'proofs': [paid, deficient]}
        self.assertEqual(analyze(saved, *args)[1]['lower'], 3)
        self.assertLess(analyze(['split', 0, 1, paid, deficient], *args)[1]['lower'], 3)
        for malformed in (root[:-1], ['split', 4, 1, deficient, paid],
                          ['empty'], ['use', 0], ['split', 1, 2, paid, paid],
                          {'tree': ['use', -1], 'proofs': [deficient]}):
            with self.assertRaises(ValueError):
                analyze(malformed, *args)

    def test_reference_reuse_and_impossible(self):
        proof = {'den': 10, 'claims': [[37, 82, 7, [[0, 1, 2], [0, 2, 5], [2, 2, 8]]]]}
        root = ['split', 0, 2, ['use', 0], ['split', 1, 1, ['use', 0],
                                           ['split', 0, 3, ['empty'], ['use', 0]]]]
        doc = dict(proofs=[proof], tree=root)
        args = [37, 82], [[8, 1, 1], [6, 3, 6]], [(0, 0), (0, 1), (1, 0), (1, 1)], 0
        requests, info = analyze(doc, *args)
        self.assertEqual(len(requests.splitlines()), 1)
        self.assertEqual(info['impossible'], 1)
        self.assertEqual(info['lower'], 1)


if __name__ == '__main__':
    unittest.main()
