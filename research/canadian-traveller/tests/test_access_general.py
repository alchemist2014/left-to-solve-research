"""Predeparture access, independent input checks, extreme games and certificates."""

import unittest


class BundleTests(unittest.TestCase):
    def test_graph_orientation_and_observations(self):
        from experiments.access.panel import encode, decode

        sites = {17: 0, 2: 1}
        roads = [
            (0, 1, [(10, 2, 1), (12, 4, 3)]),
            (0, 1, [(13, 4, 2)]),
            (0, 1, [(9, 3, 2)]),
            (0, 1, [(14, 6, 1), (15, 3, 2)]),
        ]
        encoded = encode(2, roads, sites, {0: 2})
        rows = [tuple(map(int, row.split())) for row in encoded.splitlines()]
        self.assertEqual(
            rows,
            [
                (2, 4, 2),
                (2, 1),
                (17, 0),
                (0, 1, 1),
                (0, 1, 2),
                (0, 1, 2),
                (0, 1, 0),
                (2, 17, 0),
                (17, 2, 1, 0),
            ],
        )
        self.assertEqual(decode(4, sites, "2 17 0 1 1 2\n17 2 1 0 0\n"), ({0: 2}, {(1, 2): 1}))
        with self.assertRaises(ValueError):
            encode(2, roads + roads[:1], sites, {0: 2})
        with self.assertRaises(ValueError):
            encode(2, roads, sites, {0: 4})
        with self.assertRaises(ValueError):
            encode(2, roads, {17: 0, 2: 0}, {0: 2})

    def test_untrusted_loss_rows_rejected(self):
        from experiments.access.panel import decode

        for bad in [
            "0 0 0 0",
            "1 0 0 0",
            "0 1 0 1",
            "0 1 1 0 4",
            "0 1 0 1 -1 3",
            "0 1 0 1 3 2",
            "0 1 0 1 3 3",
            "0 1 0 2 2 3 2 3",
            "0 1 0 2 1 2 0 1",
            "0 1 1 1 0 0 1",
            "0 1 2 0 0 0",
            "0 1 2 0 1 0",
            "0 1 0 0 2",
            "0 1 -1 0",
            "",
            "0 1 0 0\n1 0 0 0",
            "nan",
            "0 1 0 0\ngarbage",
        ]:
            with self.subTest(row=bad):
                with self.assertRaises(ValueError):
                    decode(4, {0: 0, 1: 2}, bad + "\n1 0 0 0\n")

    def test_rows_by_pair_not_by_closure(self):
        from experiments.access.panel import rows

        sites = {10: 1, 18: 3}
        roads = [
            (1, 3, [(0, 1, 1), (1, 2, 1)]),
            (1, 3, [(2, 1, 2)]),
            (1, 3, [(3, 2, 2), (4, 3, 2), (5, 1, 2)]),
        ]
        data = list(rows(roads, sites, {0: 1}, {(1, 2): 2}))
        self.assertEqual(data, [(10, 18, 1, 2, 0, 0), (18, 10, 0, 0, 1, 3)])


class GeneralGames(unittest.TestCase):
    def test_all_closures_and_all_trips(self):
        from experiments.access_audit.games import examine

        two = examine(4, 2, raw=True)
        self.assertEqual(two["essential"], 10)
        self.assertEqual(two["queries"], 4)
        self.assertEqual(two["sites"], 5)
        three = examine(3, 3, raw=True)
        self.assertEqual(three["essential"], 7)
        self.assertEqual(three["queries"], 3)
        self.assertEqual(three["sites"], 5)
        four = examine(4, 4)
        self.assertEqual(four["essential"], 15)
        self.assertEqual(four["queries"], 4)
        self.assertEqual(four["sites"], 9)
        with self.assertRaises(ValueError):
            examine(0, 2)

    def test_padding_reduction(self):
        from experiments.access_audit.games import cover_case

        path = cover_case(3, [(0, 1), (1, 2)])
        self.assertEqual((path["cover"], path["adaptive"]), (1, 5))
        tri = cover_case(3, [(0, 1), (1, 2), (0, 2)])
        self.assertEqual((tri["cover"], tri["adaptive"]), (2, 6))
        with self.assertRaises(ValueError):
            cover_case(3, [(1, 2)])
