"""Certificates for simultaneous questions contain no partial last branches."""

import unittest


class RoundLimits(unittest.TestCase):
    def test_strict_batch_price(self):
        from experiments.access_audit.rounds import verify

        w = dict.fromkeys(range(8), 1)
        b = {(0, 1): 1, (0, 2): 2, (0, 3): 4, (4, 5): 8, (6, 7): 16}
        one = verify(w, {}, b, [list(w)], 8)
        self.assertEqual(one["checked"], 8)
        two = verify(w, {}, b, [[0, 4], [6, 7]], 5)
        self.assertEqual(two["checked"], 5)
        self.assertEqual(two["mode"], "local labelings")
        three = verify(w, {}, b, [[0], [4, 6], []], 4)
        self.assertEqual(three["checked"], 4)
        self.assertEqual(three["mode"], "last question")
        for order, cost in [
            ([[0, 4, 6], []], 6),
            ([[0], [4, 6]], 4),
            ([[0], [4, 4, 6], []], 4),
            ([[0], [4, 6], []], 3),
            ([[0], [4, 6], []], 5),
            ([[0, 4, 6]], 3),
        ]:
            with self.subTest(order=order), self.assertRaises(ValueError):
                verify(w, {}, b, order, cost)

    def test_gap_is_not_a_certificate(self):
        from experiments.access_audit.rounds import verify

        w = {1: 2, 2: 1, 3: 2}
        a = {1: 3, 2: 1}
        b = {(1, 3): 4}
        with self.assertRaises(ValueError):
            # All tests are legal, but this lower method ignores the
            # assignment in which a forced activation changes the price.
            verify(w, a, b, [[1], [2, 3]], 5)
