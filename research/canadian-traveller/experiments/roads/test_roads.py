"""Synthetic checks independent of the archived inputs."""
import csv
import heapq
import itertools
import math
from pathlib import Path
import tempfile
import unittest

import prepare as p


def network(coords, rows):
    r = p.Roads()
    for i, (lon, lat) in enumerate(coords):
        r.node(1000 + i, lon, lat)
    for i, (u, v, way, *directions) in enumerate(rows):
        r.segment(u, v, way, i, *(directions or [True, True]))
    r.finish()
    return r


def distances(arcs, start):
    labels, todo = {}, [(0, start)]
    while todo:
        d, u = heapq.heappop(todo)
        if u in labels:
            continue
        labels[u] = d
        for source, target, cost in arcs:
            if source == u:
                heapq.heappush(todo, (d + cost, target))
    return labels


class FilterTests(unittest.TestCase):
    def test_pinned_shape_input_without_download_index(self):
        with tempfile.TemporaryDirectory() as d:
            fake = Path(d) / "RouteBlocked.cpg"
            fake.write_bytes(b"UTF-8")
            p.check_shape_file(fake)
            fake.write_bytes(b"UTF-16")
            with self.assertRaises(ValueError):
                p.check_shape_file(fake)

    def test_filters_and_directions(self):
        for kind in ("residential", "service", "trunk_link", "primary", "living_street"):
            self.assertIsNone(p.exclusion({"highway": kind}))
        base = {"highway": "service"}
        for tags in ({"highway": "footway"}, {"highway": "construction"},
                     {"highway": "track"}, {"area": "yes"}, {"access": "private"},
                     {"motorcar": "no"}, {"motor_vehicle": "destination"},
                     {"vehicle": "delivery"}, {"access": "customers"},
                     {"service": "parking_aisle"}, {"service": "driveway"},
                     {"bridge": "collapsed"}, {"impassable": "yes"}):
            self.assertTrue(p.exclusion(base | tags), tags)
        self.assertEqual(p.directions({"junction": "roundabout"}), (True, False))
        self.assertEqual(p.directions({"highway": "motorway", "oneway": "no"}), (True, True))
        self.assertEqual(p.directions({"oneway": "-1"}), (False, True))

    def test_distinct_ids_same_coordinates_and_degeneracies(self):
        xml = """<osm version="0.6">
        <node id="1" lat="18.01" lon="-66.0"/>
        <node id="2" lat="18" lon="-66.0"/>
        <node id="3" lat="18" lon="-66.0"/>
        <node id="4" lat="18" lon="-66.01"/>
        <way id="21"><nd ref="1"/><nd ref="2"/><nd ref="2"/><tag k="highway" v="tertiary"/></way>
        <way id="22"><nd ref="3"/><nd ref="4"/><tag k="highway" v="tertiary"/></way>
        <way id="23"><nd ref="2"/><nd ref="3"/><tag k="highway" v="footway"/></way>
        </osm>"""
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "tiny.osm"
            f.write_text(xml)
            r = p.read_roads(f)
        self.assertEqual(list(r.osm), [1, 2, 3, 4])
        self.assertEqual(list(zip(r.u, r.v)), [(0, 1), (2, 3)])
        self.assertEqual(int(r.cm[0]), round(p.GEOD.inv(-66, 18.01, -66, 18)[2] * 100))
        self.assertTrue(min(r.cm) > 0)
        zero = network([(-66, 18), (-66, 18)], [(0, 1, 20)])
        self.assertEqual(list(zero.cm), [1])


class SnapTests(unittest.TestCase):
    def test_segment_interior_and_alternatives(self):
        r = network([(-66.002, 18), (-65.998, 18), (-66, 18.0002),
                     (-66, 18.004), (-66, 18.0003)],
                    [(0, 1, 20), (2, 3, 22), (2, 4, 22)])
        s = p.Snapper(r)
        result = s.segments(-66, 18)
        self.assertEqual([i for i, m in result], [0, 1, 2])
        self.assertLess(result[0][1], 0.01)
        self.assertAlmostEqual(result[1][1], 22.14, delta=0.1)
        self.assertEqual(s.node(-66, 18)[0], 2)
        self.assertEqual(s.node(-67, 18)[0], 0)
        self.assertGreater(s.segments(-67, 18)[0][1], 100)

    def test_equidistant_way_tie_order(self):
        r = network([(-66, 18), (-66, 18.001)], [(0, 1, 70), (0, 1, 30)])
        self.assertEqual([i for i, m in p.Snapper(r).segments(-66, 18)], [1, 0])


class CompressionTests(unittest.TestCase):
    def setUp(self):
        # Branch with positive loop and leaf, two parallel routes, isolated site,
        # disconnected protected edge, and component having no protected vertex.
        self.r = network([(-66 + i * .001, 18) for i in range(15)],
                         [(0, 1, 21), (1, 2, 21), (2, 3, 22, True, False),
                          (3, 4, 22), (2, 5, 23), (4, 5, 23, False, True),
                          (4, 6, 24, False, True), (6, 7, 25),
                          (2, 8, 26), (8, 9, 26), (9, 2, 26),
                          (10, 11, 27), (13, 14, 28)])
        self.sites = {0, 4, 6, 12}
        self.matches = {1, 2, 11}

    def test_routes_for_all_failure_subsets(self):
        r = self.r
        g = p.compress(r, self.sites, self.matches)
        self.assertEqual(set(g.nodes), {0, 1, 2, 3, 4, 6, 10, 11, 12})
        self.assertEqual(len(g.chains), 7)
        self.assertEqual(len(set(g.components.values())), 3)
        self.assertEqual(set(g.matches), self.matches)
        for edge, idx in g.matches.items():
            self.assertEqual(g.chains[idx].edges, (edge,))
        for k in range(4):
            for closed in itertools.combinations(self.matches, k):
                for directed in (False, True):
                    raw, slim = [], []
                    for i, (u, v, cm, f, b) in enumerate(zip(r.u, r.v, r.cm, r.forward, r.reverse)):
                        if i in closed:
                            continue
                        if not directed or f:
                            raw.append((u, v, cm))
                        if not directed or b:
                            raw.append((v, u, cm))
                    for c in g.chains:
                        if set(closed).intersection(c.edges):
                            continue
                        u, v = c.vertices[0], c.vertices[-1]
                        if not directed or c.forward:
                            slim.append((u, v, c.cm))
                        if not directed or c.reverse:
                            slim.append((v, u, c.cm))
                    for s in g.nodes:
                        a, b = distances(raw, s), distances(slim, s)
                        for t in g.nodes:
                            self.assertEqual(a.get(t, math.inf), b.get(t, math.inf))

    def test_preserve_multiedges(self):
        g = p.compress(self.r, self.sites, set())
        self.assertEqual(sum(c.vertices[0] == 2 and c.vertices[-1] == 4
                             for c in g.chains), 2)
        self.assertFalse(any(c.vertices[0] == c.vertices[-1] for c in g.chains))

    def test_export_thresholds_preserve_ids(self):
        r = network([(-66.001, 18), (-65.999, 18)], [(0, 1, 70), (0, 1, 30)])
        reports = [p.Report(i, f"2017-09-2{i}T00:00:00Z", -66, 18 + dy)
                   for i, dy in enumerate((.0002, .0004, .0008, .002))]
        hospitals = [p.Site(37, "PLACE", -66.001, 18)]
        with tempfile.TemporaryDirectory() as d:
            p.prepare(r, reports, hospitals, Path(d))
            def read(name):
                with (Path(d) / (name + ".tsv")).open() as f:
                    return list(csv.DictReader(f, delimiter="\t"))
            rows = read("reports")
            self.assertEqual([x["date"] for x in rows], [x.stamp[:10] for x in reports])
            self.assertEqual([int(x["edge"]) >= 0 for x in rows], [True, True, True, False])
            self.assertEqual([int(x["edge25"]) >= 0 for x in rows], [True, False, False, False])
            self.assertEqual([int(x["edge50"]) >= 0 for x in rows], [True, True, False, False])
            self.assertTrue(all(x["edge100"] == x["edge"] for x in rows))
            self.assertEqual([x["ways100"] for x in rows], ["2", "2", "2", "0"])
            self.assertEqual([x["ambiguous"] for x in rows], ["1", "1", "1", "0"])
            self.assertEqual(len(read("alternatives")), 6)
            self.assertEqual(len(read("nodes")), 2)
            self.assertEqual(len(read("edges")), 2)
            self.assertEqual(len(read("polylines")), 2)
            self.assertEqual(read("hospitals")[0]["node"], "0")


if __name__ == "__main__":
    unittest.main()
