"""Adversarial checks against exported data, run without the archived inputs."""
import csv
from pathlib import Path
import tempfile
import unittest

import prepare as p
import verify as v


class DataChecks(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.folder = Path(temp.name)
        roads = p.Roads()
        for i in range(5):
            roads.node(50 - i, -66.0 + i * .001, 18)
        for i in range(4):
            roads.segment(i, i + 1, 11, i, True, i == 3)
        roads.finish()
        reports = [p.Report(9, "2017-09-21T00:00:00Z", -66.0, 18)]
        sites = [p.Site(8, "ONE", -66, 18), p.Site(19, "TWO", -65.996, 18)]
        p.prepare(roads, reports, sites, self.folder)
        self.roads = roads

    def replace(self, name, key, value):
        path = self.folder / (name + ".tsv")
        with path.open() as f:
            rows = list(csv.DictReader(f, delimiter="\t"))
        rows[0][key] = value
        with path.open("w", newline="") as f:
            writer = csv.DictWriter(f, fieldnames=list(rows[0]), delimiter="\t")
            writer.writeheader()
            writer.writerows(rows)

    def test_geodesic_and_routes(self):
        graph = v.inspect(self.folder)
        counts = v.compare(graph, self.roads)
        self.assertEqual(len(counts), 4)
        self.assertEqual(counts["undirected_open"], len(graph.nodes))

    def test_reject_corrupt_length(self):
        self.replace("edges", "cm", "3")
        with self.assertRaises(ValueError):
            v.inspect(self.folder)

    def test_reject_wrong_match(self):
        self.replace("reports", "edge25", "-1")
        with self.assertRaises(ValueError):
            v.inspect(self.folder)

    def test_reject_inverted_direction(self):
        self.replace("edges", "forward", "1")
        with self.assertRaises(ValueError):
            v.compare(v.inspect(self.folder), self.roads)

    def test_candidate_directions_checked_even_when_not_closed(self):
        graph = v.inspect(self.folder)
        # A nonprimary candidate can be wrong even when all tested routes
        # and their distances happen to be unchanged.
        graph.blocked.clear()
        self.roads.reverse[0] = 1
        with self.assertRaisesRegex(ValueError, "raw candidate"):
            v.compare(graph, self.roads)


if __name__ == "__main__":
    unittest.main()
