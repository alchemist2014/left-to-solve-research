"""Simultaneous predeparture reports versus unrestricted finite decision trees."""
from functools import cache
from itertools import combinations, product
from math import inf
import unittest

from experiments.access.batches import plan, score
from tests.test_access_adaptive import covers, unit_game
from tests.test_access_oracle import Physical, chains, intervals, tiny_panels


class Simultaneous:
    """Exhaust every informative next batch on the actual remaining worlds."""

    def __init__(self, outputs, choices):
        self.root = (1 << len(outputs)) - 1
        self.clear = 1 << list(outputs).index(frozenset())
        self.answers = {q: sum(1 << i for i, w in enumerate(outputs) if q & w) for q in choices}
        classes = {}
        for i, y in enumerate(outputs.values()):
            classes[y] = classes.get(y, 0) | (1 << i)
        self.equal = [classes[y] for y in outputs.values()]
        self.cost = cache(self._cost)

    def decided(self, worlds):
        first = (worlds & -worlds).bit_length() - 1
        return not worlds & ~self.equal[first]

    @staticmethod
    def partition(worlds, tests):
        # The complete answer vector is known before any new choice.
        cells = [worlds]
        for q in tests:
            cells = [part for cell in cells for part in (cell & q, cell & ~q) if part]
        return cells

    def _cost(self, worlds, rounds):
        if self.decided(worlds):
            return 0
        if not rounds:
            return inf
        questions = {worlds & q for q in self.answers.values()} - {0, worlds}
        best = inf
        for count in range(1, len(questions) + 1):
            if count >= best:
                break
            for batch in combinations(questions, count):
                worst = 0
                for cell in self.partition(worlds, batch):
                    worst = max(worst, self.cost(cell, rounds - 1))
                    if count + worst >= best:
                        break
                best = min(best, count + worst)
                if best == count:
                    return best
        return best

    def replay(self, blocks, batches):
        """Force only the clear batches. Optimize each other transcript independently."""
        remaining = self.root
        paid = worst = 0
        for turn, batch in enumerate(batches, 1):
            tests = [self.answers[q] for e in batch for q in blocks[e]]
            paid += len(tests)
            for cell in self.partition(remaining, tests):
                if cell & self.clear:
                    remaining = cell
                else:
                    worst = max(worst, paid + self.cost(cell, len(batches) - turn))
        return max(worst, paid) if self.decided(remaining) else inf


class Batches(unittest.TestCase):
    def compare(self, weights, single, double, data, expected=None):
        outputs, choices, blocks = data
        oracle = Simultaneous(outputs, choices)
        for rounds in range(1, 5):
            with self.subTest(rounds=rounds):
                value = oracle.cost(oracle.root, rounds)
                if expected is not None:
                    self.assertEqual(value, expected[rounds - 1])
                lower, batches = plan(weights, single, double, rounds)
                self.assertEqual(len(batches), rounds)
                self.assertIs(type(lower), int)
                upper = score(weights, single, double, batches)
                self.assertEqual(upper, oracle.replay(blocks, batches))
                self.assertLessEqual(lower, value)
                self.assertLessEqual(value, upper)
                if len(set(single).union(*double)) <= 8 or rounds == 1:
                    self.assertEqual(lower, upper)

    def test_raw_worlds_allow_partial_and_overlapping_questions(self):
        for sites, roads in tiny_panels():
            panel = Physical(roads, sites)
            single, double = panel.labels()
            for cap in (0, 2, -1):
                with self.subTest(roads=roads, cap=cap):
                    choices = intervals(roads, cap)
                    blocks = covers(roads, choices)
                    weights = {e: len(block) for e, block in blocks.items()}
                    self.compare(weights, single, double, (panel.outputs, choices.values(), blocks))

    def test_no_useful_report(self):
        for weights in ({}, {15: 2}):
            self.compare(weights, {}, {}, unit_game(weights, {}, {}), [0, 0, 0, 0])

    def test_two_negative_intervals_can_share_one_failure(self):
        roads = chains((0, 1, 3, 3, 3), (0, 1, 3, 3, 3))
        panel = Physical(roads, {0: 0, 1: 1})
        choices = intervals(roads, 2)
        oracle = Simultaneous(panel.outputs, choices.values())
        first = oracle.answers[choices[0, 0, 2]]
        same = first & oracle.answers[choices[0, 1, 2]]
        distinct = first & oracle.answers[choices[1, 0, 2]]
        self.assertEqual(oracle.cost(same, 0), inf)
        self.assertEqual(oracle.cost(same, 1), 2)
        self.assertEqual(oracle.cost(distinct, 0), 0)
        self.assertEqual(score({0: 2, 1: 2}, *panel.labels(), [[0], []]), 4)

    def test_two_disjoint_pairs(self):
        weights = dict.fromkeys(range(4), 1)
        double = {(0, 1): 1, (2, 3): 2}
        for rounds, expected in enumerate([4, 3, 3, 3], 1):
            lower, batches = plan(weights, {}, double, rounds)
            self.assertEqual(len(batches), rounds)
            self.assertEqual(lower, expected)
            self.assertEqual(score(weights, {}, double, batches), expected)
        self.assertEqual(score(weights, {}, double, [[0, 2], []]), 3)
        with self.assertRaises(ValueError):
            score(weights, {}, double, [[0], [2]])

    def test_three_rounds_improve_on_two(self):
        weights = dict.fromkeys(range(8), 1)
        double = {(0, 1): 1, (0, 2): 1, (0, 3): 1, (4, 5): 2, (6, 7): 4}
        self.compare(weights, {}, double, unit_game(weights, {}, double), [8, 5, 4, 4])
        self.assertEqual(score(weights, {}, double, [[0], [4, 6], []]), 4)
        # All three reports are paid if the hub fails in a shared first batch.
        self.assertEqual(score(weights, {}, double, [[0, 4, 6], [], []]), 6)

    def test_weighted_pairs_need_a_fourth_round(self):
        # Exhausting the (r+1)^8 assignments of these four independent pairs
        # gives a strict improvement at each round through the fourth.
        weights = dict(enumerate([1, 4, 1, 3, 1, 2, 1, 1]))
        double = {(i, i + 1): 1 << i for i in range(0, 8, 2)}
        for r, optimum in enumerate((14, 7, 6, 5), 1):
            lower, batches = plan(weights, {}, double, r)
            self.assertEqual(len(batches), r)
            self.assertEqual((lower, score(weights, {}, double, batches)), (optimum, optimum))
        self.assertEqual(score(weights, {}, double, [[0], [2], [4], [6, 7]]), 5)

    def test_forcing_all_single_cuts_into_round_one_can_be_suboptimal(self):
        # If 0 fails, the single loss due to 1 is already known. Pay for 2
        # instead of 1 on that branch. The projection alone misses this choice.
        weights = {0: 1, 1: 2, 2: 2}
        single = {0: 3, 1: 1}
        double = {(0, 2): 4}
        self.assertEqual(score(weights, single, double, [[0, 1], []]), 5)
        self.assertEqual(score(weights, single, double, [[0], [1]]), 3)
        self.compare(weights, single, double, unit_game(weights, single, double), [5, 3, 3, 3])

    def test_projected_schedules_and_bounds_against_full_games(self):
        weights = dict.fromkeys(range(9), 1)
        for single, double, expected in [
            # Every extra question can be necessary despite a cheap projection.
            ({0: 1}, {(0, i): 2 for i in range(1, 9)}, [9, 9, 9, 9]),
            # Charging all forced chains in the first batch can overprice a plan.
            ({0: 3, 1: 1, 2: 1, 3: 1, 4: 1}, {(0, i): 4 for i in range(5, 9)}, [9, 5, 5, 5]),
            ({}, {(0, i): 1 for i in range(1, 9)}, [9, 9, 9, 9]),
            ({}, {(i, i + 1): 1 for i in range(8)}, [9, 6, 6, 6]),
            ({8: 4}, {(0, 1): 1, (0, 2): 1, (0, 3): 1, (4, 5): 2, (6, 7): 4}, [9, 6, 5, 5]),
        ]:
            with self.subTest(single=single, double=double):
                self.compare(weights, single, double, unit_game(weights, single, double), expected)

    def test_every_assignment_against_batch_transcripts(self):
        weights = {2: 2, 7: 1, 11: 1, 23: 2}
        single = {2: 3, 11: 1}
        double = {(2, 7): 4, (7, 23): 1}
        outputs, choices, blocks = unit_game(weights, single, double)
        oracle = Simultaneous(outputs, choices)
        for rounds in range(1, 5):
            optimum = inf
            # Assign each chain to a round or leave it untouched.
            for labels in product(range(rounds + 1), repeat=len(weights)):
                batches = [[e for e, j in zip(weights, labels) if j == k]
                           for k in range(1, rounds + 1)]
                value = oracle.replay(blocks, batches)
                optimum = min(optimum, value)
                with self.subTest(batches=batches):
                    if value == inf:
                        with self.assertRaises(ValueError):
                            score(weights, single, double, batches)
                    else:
                        self.assertEqual(score(weights, single, double, batches), value)
            self.assertEqual(optimum, oracle.cost(oracle.root, rounds))

    def test_all_single_and_double_supports_on_four_chains(self):
        weights = dict.fromkeys(range(4), 1)
        pairs = list(combinations(weights, 2))
        for forced in range(16):
            # Nested singleton losses and one new trip per minimal pair.
            single = {i: (1 << (i + 1)) - 1 for i in weights if forced & (1 << i)}
            for mask in range(64):
                double = {p: 1 << (j + 4) for j, p in enumerate(pairs) if mask & (1 << j)}
                with self.subTest(forced=forced, mask=mask):
                    self.compare(weights, single, double, unit_game(weights, single, double))

    def test_invalid_dispatches(self):
        weights = {0: 1, 1: 1, 2: 1}
        single = {0: 1}
        double = {(1, 2): 2}
        for batches in (None, [], [None], [0, 1, 2], [[0, 1, 2, 0]], [[0, 1], [1, 2]],
                        [[0, 1, 2, 9]], [[False, 1, 2]], [[0, 1.0, 2]], [[1, 2]],
                        [[0], []], [[0], [1]], [[0, 1]], [[0, 1, 2], [], [], [], []]):
            with self.subTest(batches=batches), self.assertRaises(ValueError):
                score(weights, single, double, batches)
        for rounds in (None, False, True, 1.0, -1, 0, 5):
            with self.subTest(rounds=rounds), self.assertRaises(ValueError):
                plan(weights, single, double, rounds)
