"""Single raw deletions must agree with the chain model, including at interior tails."""
from hashlib import sha256
from math import inf
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from ctp.mandatory import Network
from experiments.deadline_roads import load


def distances(n, arcs, failed):
    """All directed distances by Floyd-Warshall, dropping both arcs of a failure."""
    d = [[inf] * n for _ in range(n)]
    for u in range(n):
        d[u][u] = 0
    for u, v, w, e in arcs:
        if e != failed:
            d[u][v] = min(w, d[u][v])
    for k, row in enumerate(d):
        for i in range(n):
            for j in range(n):
                d[i][j] = min(d[i][j], d[i][k] + row[j])
    return d


class DeadlineRoads(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "raw.txt"

    def roads(self, n, edges, sites):
        with self.path.open("w", encoding="ascii") as f:
            print(n, len(edges), file=f)
            for row in edges:
                print(*row, file=f)
        return load(self.path, sites)

    def test_parallel_chains_and_pinned_sites(self):
        edges = [
            (5, 8, 13, 1, 1), (8, 6, 19, 1, 1), (5, 4, 11, 0, 1),
            (2, 4, 7, 1, 1), (2, 6, 17, 1, 1), (2, 8, 100, 0, 1),
            (2, 7, 19, 1, 0), (8, 7, 19, 1, 0),  # neither direction
            (5, 9, 12, 1, 1), (11, 9, 7, 1, 0),  # dangling tree
            (8, 12, 2, 1, 1), (12, 13, 3, 1, 1), (8, 13, 5, 1, 1),  # return
            (4, 4, 2, 1, 1),  # raw self-loop
        ] + [(0, 1, 1, 1, 1)] * 3  # disconnected, has no site
        sites = {99: 8, 17: 2, 55: 10}
        r = self.roads(14, edges, sites)
        self.assertIsInstance(r.net, Network)
        self.assertEqual(r.vertices, (2, 8, 10))
        self.assertEqual(r.sites, {17: 0, 99: 1, 55: 2})
        self.assertEqual(r.chains, ((3, 2, 0), (4, 1), (5,), (6, 7)))
        self.assertEqual(r.net.graph.edges, ((0, 1, 31), (0, 1, 36),
                                             (0, 1, 100), (0, 1, 38)))
        self.assertEqual(r.net.out, [[(1, 31, 0), (1, 36, 1)],
                                     [(0, 36, 1), (0, 100, 2)], []])
        self.assertEqual(r.expand(0, 0), (3, 2, 0))
        self.assertEqual(r.offsets(0, 0), (0, 7))
        self.assertEqual(r.expand(1, 1), (1, 4))
        self.assertEqual(r.offsets(1, 0), (0, 17))
        self.assertEqual(r.offsets(1, 1), (0, 19))
        self.assertEqual(r.offsets(2, 1), (0,))
        for f in (r.expand, r.offsets):
            for e, u in ((0, 1), (2, 0), (3, 1), (3, 0), (1, 2), (-1, 1),
                         (4, 0), (True, 0), (1, False)):
                with self.assertRaises(ValueError):
                    f(e, u)
        info = r.describe()
        self.assertEqual(info["raw_sha256"], sha256(self.path.read_bytes()).hexdigest())
        graph = b"3 4\n0 1 31 1 0\n0 1 36 1 1\n0 1 100 0 1\n0 1 38 0 0\n"
        self.assertEqual(info["macro_sha256"], sha256(graph).hexdigest())
        self.assertEqual(info["retained_segments"], 8)
        self.assertEqual(info["neither_direction"], 1)
        self.assertEqual(info, load(self.path, dict(reversed(sites.items()))).describe())
        changed = load(self.path, {17: 8, 99: 2, 55: 10}).describe()
        self.assertNotEqual(changed["sites_sha256"], info["sites_sha256"])

    def test_reverse_prefix_ends_at_the_one_way_departure(self):
        edges = [(0, 1, 3, 1, 1), (1, 2, 4, 0, 1), (2, 3, 8, 1, 1)]
        r = self.roads(4, edges, {10: 3, 20: 0})
        self.assertEqual(r.chains, ((0, 1, 2),))
        self.assertEqual(r.offsets(0, 1), (0, 8))
        self.assertEqual(r.expand(0, 1), (2, 1, 0))
        self.assertEqual(r.net.out, [[], [(0, 15, 0)]])

    def test_isolates(self):
        r = self.roads(4, [], {17: 1, 66: 3})
        self.assertEqual(r.vertices, (1, 3))
        self.assertEqual(r.chains, ())
        self.assertEqual(r.describe()["retained_segments"], 0)

    def test_extra_anchors_preserve_raw_checks_on_nonshortest_route(self):
        # Clear route 0,1,2,3,4 costs 26. The direct alternative costs 23.
        # A blockage of segment 1 allows return for total travel 3 + 3 + 23.
        # At either later blockage the one-way step prevents going back.
        edges = [(0, 1, 3, 1, 1), (1, 2, 5, 1, 0), (2, 3, 7, 1, 1),
                 (3, 4, 11, 1, 1), (0, 4, 23, 1, 1)]
        for anchors in ((), (1,), (2,), (3,), (1, 2, 3)):
            r = self.roads(5, edges, {u: u for u in (0, *anchors, 4)})
            arcs = [(u, v, w, e) for u, row in enumerate(r.net.out) for v, w, e in row]
            for cap, expected in ((26, [1, 2, 3]), (28, [1, 2, 3]),
                                  (29, [2, 3]), (1000, [2, 3])):
                u, length, paid = r.sites[0], 0, []
                while u != r.sites[4]:
                    v, w, c = next(step for step in r.net.out[u]
                                   if step[0] > u and 4 not in r.chains[step[2]])
                    recovery = distances(len(r.vertices), arcs, c)[u][r.sites[4]]
                    free = sum(length + 2 * x + recovery <= cap for x in r.offsets(c, u))
                    paid.extend(r.expand(c, u)[free:])
                    length += w
                    u = v
                self.assertEqual((length, paid), (26, expected))

    def test_invalid_input(self):
        for raw in ("", "2 -1\n", "0 0\n", "2 1\n", "2 0\n0 1 1 1 1\n",
                    "2 1\n0 1 1 0\n", "2 1\n0 2 1 1 0\n", "2 1\n0 1 0 1 1\n",
                    "2 1\n-1 0 1 0 1\n", "2 1\n0 1 3 1 2\n",
                    f"2 1\n0 1 {2 ** 64} 1 1\n"):
            self.path.write_text(raw)
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                load(self.path, {1: 0})
        for sites in (None, {}, {1: -1}, {0: 2}, {0: True}, {True: 0},
                      {"12": 0}, {1: 0, 2: 0}):
            with self.subTest(sites=sites), self.assertRaises(ValueError):
                self.roads(2, [], sites)

    def test_source_hash_uses_the_parsed_bytes(self):
        original = b"2 1\r\n0 1 53 1 0\r\n"
        self.path.write_bytes(original)
        with patch.object(Path, "open", wraps=self.path.open) as opened:
            r = load(self.path, {0: 0, 1: 1})
        self.assertEqual(opened.call_count, 1)
        self.assertEqual(r.describe()["raw_sha256"], sha256(original).hexdigest())

    def test_single_segment_worlds(self):
        rng = Random(719337)
        for _ in range(140):
            n = rng.randrange(2, 10)
            edges = [(rng.randrange(n), rng.randrange(n), rng.randrange(1, 24),
                      rng.randrange(2), rng.randrange(2))
                     for _ in range(rng.randrange(2 * n + 1))]
            sites = {100 + u: u for u in rng.sample(range(n), rng.randint(1, n))}
            r = self.roads(n, edges, sites)
            raw = []
            for e, (u, v, w, f, b) in enumerate(edges):
                if f:
                    raw.append((u, v, w, e))
                if b:
                    raw.append((v, u, w, e))
            macro = [(u, v, w, e) for u, row in enumerate(r.net.out) for v, w, e in row]
            parent = {e: c for c, chain in enumerate(r.chains) for e in chain}
            self.assertEqual(len(parent), sum(map(len, r.chains)))
            worlds = {}
            for f in (None, *range(len(edges))):
                worlds[f] = distances(n, raw, f)
                expected = [[worlds[f][u][v] for v in r.vertices] for u in r.vertices]
                self.assertEqual(distances(len(r.vertices), macro, parent.get(f)), expected)
            for a, b, w, c in macro:
                x, length = r.vertices[a], 0
                offsets = r.offsets(c, a)
                for j, f in enumerate(r.expand(c, a)):
                    if j < len(offsets):
                        self.assertEqual(offsets[j], length)
                    for t in r.vertices:
                        via_entry = length + worlds[f][r.vertices[a]][t]
                        self.assertEqual(worlds[f][x][t], via_entry if j < len(offsets) else inf)
                    u, v, cm, p, q = edges[f]
                    self.assertTrue((x == u and p) or (x == v and q))
                    x = v if x == u else u
                    length += cm
                self.assertEqual((x, length), (r.vertices[b], w))
