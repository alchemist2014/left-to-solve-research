"""Structural and physical examples for the offline atlas."""
import json
import unittest

from atlas.derive import (PathBook, packed, labels, baseline, assess, build_cover,
                          index_pairs, summarize, position)
from atlas.shore import stitch, simplify
from atlas.publish import html


class AtlasInputs(unittest.TestCase):
    def setUp(self):
        self.points = [7, 31, 46]
        self.sample = [[s, t, 100, 110, [2]] for s in self.points
                       for t in self.points if s != t]
        self.roads = [(0, 1, [(121, 10000, 3), (100, 15000, 3), (129, 42132, 3)]),
                      (1, 2, [(90, 3000, 1)]),
                      (0, 1, [(111, 20000, 2)])]

    def test_labels_and_escape(self):
        sites = labels([("7", "MAYAGUEZ"), ("31", "CASTAÑER"),
                        ("46", "MAYAGUEZ"), ("7", "HATO REY")], self.points)
        self.assertEqual(sites, {7: "Mayagüez / Hato Rey", 31: "Castañer", 46: "Mayagüez"})
        self.assertRaises(ValueError, labels, [(7, "")], [7])
        self.assertRaises(ValueError, labels, [(7, "PONCE")], [31])
        value = ["café</script><script>alert(42)</script>", "&", "\u2028"]
        tag = packed(value)
        self.assertNotIn("<", tag)
        self.assertNotIn("&", tag)
        self.assertEqual(json.loads(tag), value)
        page = html(value, {})
        self.assertNotIn("café</script>", page)
        self.assertIn(tag, page)

    def test_multiplicity(self):
        result = index_pairs(self.points, self.sample)
        self.assertEqual(result[7, 31], (100, 110, [2]))
        for bad in [self.sample[:-1], self.sample + self.sample[:1],
                    self.sample[:-1] + [[31, 31, 10, 10, [2]]]]:
            self.assertRaises(ValueError, index_pairs, self.points, bad)
        for cost in [0, 99, 201, -1]:
            rows = [[7, 31, 100, cost, []]] + self.sample[1:]
            self.assertRaises(ValueError, index_pairs, self.points, rows)
        no_purchase = [[7, 31, 100, -1, []]] + self.sample[1:]
        no_purchase[1] = [7, 46, 100, 200, [2]]
        self.assertEqual(index_pairs(self.points, no_purchase, True)[7, 31], (100, -1, []))
        self.assertEqual(summarize([(100, -1), (100, 100), (1000, 1100)])["mean"],
                         50)
        stats = summarize([(100, 100+i) for i in range(20)])
        self.assertEqual(stats["p95"], 18)
        self.assertEqual(stats["shortest"], 1)

    def test_spans(self):
        purchase = [[0, 0, 2], [0, 2, 1]]
        lookup, records = build_cover(self.roads, purchase, 25000)
        self.assertEqual(lookup, {(0, 0): 0, (0, 1): 0, (0, 2): 1})
        self.assertEqual(records, [[0, 0, 2, 25000], [0, 2, 1, 42132]])
        self.assertRaises(ValueError, build_cover, self.roads, purchase, 24999)
        for bad in [[0, 1, 0], [3, 0, 1], [0, 3, 1], [-1, 0, 1]]:
            self.assertRaises(ValueError, build_cover, self.roads, [bad], -1)
        self.assertRaises(ValueError, build_cover, self.roads, purchase*2, -1)
        self.assertEqual(len(build_cover(self.roads, [[0, 1, 2]], -1)[0]), 2)

    def test_directed_path_and_damage(self):
        d = [(67132, 0, 100), (0, -1, -1)]
        self.assertEqual(baseline(self.roads, d, 0, 1), [0])
        self.assertEqual(assess(self.roads, d, {0: 100}, 0, 1, [0], {}),
                         (67132, [], [0, 2, 25000, 25000, 67232, 67232]))
        self.assertEqual(assess(self.roads, d, {0: -1}, 0, 1, [0], {})[2], [])
        self.assertRaises(ValueError, assess, self.roads, d, {}, 0, 1, [2], {})
        self.assertRaises(ValueError, assess, self.roads, d, {}, 0, 1, [1], {})
        self.assertRaises(ValueError, assess, self.roads, d, {}, 0, 1, [0, 0], {})
        self.assertRaises(ValueError, assess, self.roads, d, {}, 0, 1, [-1], {})
        self.roads[0][2][0] = (121, 10000, 1)
        self.assertRaises(ValueError, assess, self.roads, d, {}, 0, 1, [0], {})
        paid = {(0, 0): 2, (0, 1): 1, (0, 2): 1}
        self.assertEqual(assess(self.roads, d, {}, 0, 1, [0], paid),
                         (67132, [1], []))
        d = [(0, -1, -1), (20000, 2, -1)]
        self.assertEqual(baseline(self.roads, d, 1, 0), [2])
        self.assertEqual(assess(self.roads, d, {2: -1}, 1, 0, [2], {}),
                         (20000, [], []))

    def test_reverse_damage_and_ties(self):
        # Stub replacement distances exercise both sides of the deadline.
        # In reverse, the long last segment is traversed first. A block
        # on the middle one entails a 42132 cm backtrack to chain entry.
        d = [(0, -1, -1), (67132, 0, 1)]
        self.assertRaises(ValueError, assess, self.roads, d, {0: 1}, 1, 0, [0], {})
        record = assess(self.roads, d, {0: 1}, 1, 0, [0], {(0, 1): 8, (0, 0): 4})
        self.assertEqual(record, (67132, [8, 4], [0, 2, 0, 0, 67133, 67133]))
        d = [(0, -1, -1), (67132, 0, 17132)]
        record = assess(self.roads, d, {0: 17132}, 1, 0, [0], {(0, 0): 4})
        self.assertEqual(record, (67132, [4], [0, 1, 42132, 42132, 84264, 84264]))

    def test_coding(self):
        book = PathBook()
        original = [1, 32, 65, 123, 4, 0]
        self.assertEqual(book.add(original), book.add(original))
        self.assertEqual(book.add([1, 32]), 1)
        self.assertEqual(len(book.chunks), 2)
        self.assertEqual(book.expand(0), original)
        self.assertEqual(book.used, set(original))
        self.assertRaises(ValueError, book.add, [])

    def test_map(self):
        a, b, c, d = (19, 0, 1), (25, 2, 3), (87, 4, 5), (90, 7, 8)
        ways = [[a, b], [c, d, a], [b, c]]
        self.assertEqual(stitch(ways), [[a, b, c, d, a]])
        self.assertRaises(ValueError, stitch, ways[:-1])
        self.assertRaises(ValueError, stitch, ways+ways)
        self.assertEqual(simplify([(0, 0), (1, 1), (2, 3)], 1), [(0, 0), (2, 3)])
        self.assertEqual(simplify([(0, 0), (1, 1), (2, 3)], 0), [(0, 0), (1, 1), (2, 3)])
        x, y = position(-66.262023, 18.1440625)
        self.assertGreater(x, 0)
        self.assertGreater(y, 0)
        self.assertGreater(position(-66.25, 18.14)[0], x)
        self.assertGreater(position(-66.26, 18.1)[1], y)
