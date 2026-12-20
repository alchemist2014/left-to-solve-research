"""Raw suffix grouping, partial reversals, digest orientation and gap tests."""
import unittest

from .recount import required, split, verify_cover


class Recount(unittest.TestCase):
    def test_stored_orientation(self):
        # (ID, cm, permissions), two-way prefix then a one-way segment.
        road = [(3, 3, 3), (9, 2, 1), (1, 5, 3)]
        self.assertEqual(required(road, False, 0, 10, 0), [(2, 1, 5)])
        self.assertEqual(required(road, False, 0, 10, 0, mandatory=True), [])
        self.assertEqual(required(road, False, 0, 10, -1),
                         [(0, 3, 3), (1, 9, 2), (2, 1, 5)])
        with self.assertRaises(ValueError):
            required(road, True, 0, 10, 0)
        both = [(a, cm, 3) for a, cm, _ in road]
        self.assertEqual(required(both, True, 0, 10, 10), [(0, 3, 3)])
        self.assertEqual(required(both, True, 1, 10, 10), [(1, 9, 2), (0, 3, 3)])

    def test_tie_break_and_length(self):
        steps = [(3, 2, 5), (2, 1, 4), (1, 4, 2), (0, 8, 3)]
        self.assertEqual(split(steps, 9), [steps[:2], steps[2:]])
        self.assertEqual(split(steps, -1), [steps])
        self.assertEqual(split(steps, 0), [[x] for x in steps])
        self.assertEqual(split(steps, 4), [[x] for x in steps])

    def test_frozen_cover(self):
        geometry = [(0, 1, [(3, 3, 3), (9, 2, 1), (1, 5, 3)])]
        marks = {0: {0, 2}}
        verify_cover(geometry, marks, [[0, 0, 3]], 10)
        verify_cover(geometry, marks, [[0, 0, 1], [0, 2, 1]], 9)
        for cap, plan in ((9, [[0, 0, 3]]), (10, [[0, 0, 1], [0, 2, 1]]),
                          (10, [[0, 0, 2]]), (10, [[0, 2, 2]])):
            with self.assertRaises(ValueError):
                verify_cover(geometry, marks, plan, cap)


if __name__ == '__main__':
    unittest.main()
