"""Check the exact reward of completing whole groups of reports."""
from itertools import combinations
import unittest

from checks.upgrades import build, solutions, service, complete, greedy_instance


class Activation(unittest.TestCase):
    def test_overlapping_coverage(self):
        family = [{0, 1}, {1, 2}, {2}]
        prices = [1, 2, 3]
        values = [4, 2, 6]
        data = build(family, prices, values)
        offers = solutions(data)
        r = len(values) + 2
        self.assertEqual(len(offers), r*(r-1))
        self.assertIsNone(service(offers, set()))
        before = service(offers, data.initial)
        for k in range(sum(prices)+1):
            for query in combinations([e for row in data.primary for e in row], k):
                with self.subTest(query=query):
                    gain = before - service(offers, set(query) | data.initial)
                    self.assertEqual(gain, complete(data, query))
                    self.assertEqual(gain, complete(data, iter(query)))
        self.assertEqual(before-service(offers, data.initial | data.primary[1]), 8)
        self.assertEqual(complete(data, data.primary[0] | data.primary[1]), 12)

    def test_arbitrary_short_lookahead(self):
        for k in (2, 3, 4):
            for v in (6*k, 12*k):
                data = greedy_instance(k, v)
                offers = solutions(data)
                before = service(offers, data.initial)
                candidates = sorted(set().union(*data.primary))
                for h in range(1, k):
                    gain = max(before-service(offers, data.initial | set(q))
                               for q in combinations(candidates, h))
                    self.assertEqual(gain, 2*h)
                decision = set()
                for taken in range(k):
                    actions = [before-service(offers, data.initial | decision | {a})
                               for a in range(len(data.edge)//2)]
                    decision.add(actions.index(max(actions)))
                self.assertEqual(before-service(offers, data.initial | decision), 2*k)
                self.assertEqual(before-service(offers, data.initial | data.primary[0]), v)

    def test_inputs(self):
        for sets, cost, weights in [([{0}],[0],[2]), ([{0}],[],[4]), ([{1}], [2],[4]),
                                   ([{False}], [2], [4]), ([{0.0}], [2], [4]),
                                   ([{0}], [2], [1]), ([{0}], [1], [2, 4])]:
            with self.assertRaises(ValueError):
                build(sets, cost, weights)
