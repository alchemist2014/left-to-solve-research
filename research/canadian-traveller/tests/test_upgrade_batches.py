"""Tie rules and feasibility checks for repeated short-horizon purchases."""
import unittest

from experiments.staged_audit.batches import advance, trace


class Repeated(unittest.TestCase):
    def test_strict_pair_joint_only(self):
        a, b = (0, 0, 1), (0, 1, 1)
        rows = [[1, 2, 20, [], [[*a, *b, 9]]]]
        chosen, result, mode = advance(rows, 2)
        self.assertEqual((chosen, result, mode), ([a, b], [11], 'pair'))
        self.assertEqual(advance(rows, 1), ([], [20], 'none'))

    def test_prefer_single_on_tie_with_two_slots(self):
        a, b = (0, 0, 1), (1, 0, 1)
        rows = [[1, 2, 20, [[*a, 9, 0, 0], [*b, 7, 0, 0]], []]]
        self.assertEqual(advance(rows, 2), ([a], [11], 'single'))

    def test_orders_and_replay(self):
        a, b, c = (0, 0, 1), (1, 0, 1), (2, 0, 1)
        book = {
            (): [[1, 2, 20, [[*a, 4, 0, 0], [*b, 4, 0, 0]], [[*a, *b, 11]]]],
            (a, b): [[1, 2, 9, [[*c, 4, 0, 0]], []]],
            (a,): [[1, 2, 16, [], []]],
            (a, b, c): [[1, 2, 5, [], []]],
        }
        get = lambda chosen, left: book[tuple(chosen)]
        self.assertEqual(trace(get, [20], 3)['costs'], [[0, 20], [2, 9], [3, 5]])
        self.assertEqual(trace(get, [20], 1)['plan'], [a])
        self.assertEqual(trace(get, [20], 4)['plan'], [a, b, c])
        book[a, b][0][2] = 10
        with self.assertRaises(ValueError):
            trace(get, [20], 3)
