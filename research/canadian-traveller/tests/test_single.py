"""Check the one-blockage policy against independent distances and actual walks."""
from fractions import Fraction as F
from random import Random
import unittest

from ctp.graph import Graph
from ctp.sim import World, audit
from ctp.single import build, navigate


def distances(graph, t, failed):
    """Bellman-Ford oracle from t in the graph's integer length units."""
    d = {t: 0}
    for _ in range(graph.n - 1):
        for e, (u, v, w) in enumerate(graph.edges):
            if e == failed:
                continue
            for a, b in ((u, v), (v, u)):
                if a in d and (b not in d or d[a] + w < d[b]):
                    d[b] = d[a] + w
    return d


def shared_stem(scale=1):
    # Split the length-86 edge in the worked example to break the Dijkstra
    # discovery tie in favor of s,u,w,v,t in either search direction.
    return Graph(7, [(u, v, scale * w) for u, v, w in (
        (0, 1, 90), (1, 2, 1), (2, 3, 8), (3, 4, 1),
        (0, 5, 5), (5, 6, F(171, 2)), (6, 2, F(1, 2)), (5, 4, 115))])


class Single(unittest.TestCase):
    def check_policy(self, g, s, t):
        p = build(g, s, t)
        self.assertIs(p.graph, g)
        self.assertEqual((p.s, p.t), (s, t))
        for seq in (p.paths, p.counts, p.groups, *p.paths):
            self.assertIsInstance(seq, tuple)
        self.assertIs(type(p.bits), int)
        self.assertGreaterEqual(p.bits, 0)
        size = 1 << p.bits
        self.assertEqual(len(p.paths), len(p.groups) + 1)
        self.assertEqual(len(p.counts), len(p.paths))
        self.assertTrue(all(type(n) is int and n >= 0 for n in p.counts))
        self.assertEqual(sum(p.counts), size)
        self.assertGreater(p.counts[0], 0)
        self.assertIsInstance(p.x, F)
        self.assertTrue(0 <= p.x < F(1, 2))

        worlds = {f: distances(g, t, f) for f in (None, *range(len(g.edges)))}
        base = worlds[None][s]
        def length(path):
            return sum(g.edges[e][2] for e in path)

        self.assertEqual(length(p.paths[0]), base)
        active = {}
        u, prefix = s, 0
        for e in p.paths[0]:
            d = worlds[e]
            if s in d:
                delta = F(d[s] - base, base)
                v = F(prefix + d[u] - base - d[s], base)
                if v > 0:
                    active.setdefault(delta, []).append((e, v))
            u = g.other(e, u)
            prefix += g.edges[e][2]
        self.assertEqual(u, t)
        self.assertEqual([(a.delta, a.v) for a in p.groups],
                         [(delta, max(v for _, v in members))
                          for delta, members in sorted(active.items())])
        bypassed = set()
        for group, path in zip(p.groups, p.paths[1:]):
            self.assertIsInstance(group.delta, F)
            self.assertIsInstance(group.v, F)
            bypassed.update(e for e, _ in active[group.delta])
            self.assertTrue(bypassed.isdisjoint(path))
            self.assertEqual(length(path), (1 + group.delta) * base)
            u = s
            for e in path:
                u = g.other(e, u)
            self.assertEqual(u, t)
        tail = mean = F(0)
        for a in reversed(p.groups):
            new_tail = max(tail, (p.x + a.v - a.delta) / (1 + a.delta + a.v))
            mean += (new_tail - tail) * a.delta
            tail = new_tail
        self.assertEqual(mean, p.x)

        # Test both endpoints of every nonempty draw interval, even when
        # rational input makes exhaustive enumeration of the bits infeasible.
        draws = []
        start = 0
        for path, count in zip(p.paths, p.counts):
            if count:
                self.assertEqual(p.pick(start), path)
                self.assertEqual(p.pick(start + count - 1), path)
                draws.append((start, path, count))
            start += count
        for f, d in worlds.items():
            if s not in d:
                continue
            cost = 0
            for draw, path, count in draws:
                closed = set() if f is None else {f}
                w = World(g, s, t, closed)
                widths = []

                def sample(bits):
                    widths.append(bits)
                    return draw

                self.assertIsNone(navigate(g, s, t, w.attempt, bitsource=sample, plan=p))
                self.assertIn(widths, ([p.bits],) if p.bits else ([], [0]))
                self.assertEqual(audit(g, s, t, closed, w.log), w.length)
                if f in path:
                    before = path[:path.index(f)]
                    u = s
                    for e in before:
                        u = g.other(e, u)
                    self.assertEqual([a.edge for a in w.log[:len(before) + 1]],
                                     [*before, f])
                    self.assertEqual(w.length, length(before) + d[u])
                else:
                    self.assertEqual(tuple(a.edge for a in w.log), path)
                cost += count * w.length
            self.assertLessEqual(cost, 2 * d[s] * size, (f, g.edges))
            if p.x > 0:
                self.assertLess(cost, 2 * d[s] * size, (f, g.edges))
        return p

    def test_shared_detour_stem_and_worked_fixed_point(self):
        for scale in (1, F(13, 37), 2**1200):
            p = self.check_policy(shared_stem(scale), 0, 4)
            self.assertEqual(p.paths, ((0, 1, 2, 3), (4, 5, 6, 2, 3), (4, 7)))
            self.assertEqual([(a.delta, a.v) for a in p.groups],
                             [(0, F(4, 5)), (F(1, 5), F(22, 25))])
            self.assertEqual(p.x, F(17, 235))
            self.assertTrue(all(p.counts))
            with self.assertRaises(AttributeError):
                p.bits = 0
            with self.assertRaises(AttributeError):
                p.groups[0].delta = F(1)

    def test_equal_excess_uses_peak_witness_and_bypasses_last(self):
        g = Graph(4, [(0, 1, 80), (1, 2, 10), (2, 3, 10),
                      (0, 3, 110), (2, 3, 140), (0, 2, 100)])
        p = self.check_policy(g, 0, 3)
        self.assertEqual(p.paths, ((0, 1, 2), (3,)))
        self.assertEqual(p.groups[0].v, F(3, 5))
        self.assertEqual(p.x, F(1, 32))

    def test_suffix_maximum_changes_between_fixed_point_and_half(self):
        # At x only the last detour gets mass. At 1/2 the second line
        # overtakes the last, so the rounding mixture uses a different tail.
        g = Graph(6, [(0, 1, 60), (1, 2, 18), (2, 3, 9), (3, 4, 11),
                      (4, 5, 2), (0, 2, 81), (0, 3, 95), (0, 4, 113), (0, 5, 120)])
        p = self.check_policy(g, 0, 5)
        self.assertEqual(len(p.groups), 4)
        self.assertEqual(p.x, F(19, 245))
        self.assertEqual((p.counts[1], p.counts[3]), (0, 0))

    def test_equal_arms_approach_two_with_one_bit(self):
        n = 2**1200
        g = Graph(4, [(0, 1, n-1), (1, 3, 1), (0, 2, n-1), (2, 3, 1)])
        p = self.check_policy(g, 0, 3)
        self.assertEqual((p.bits, p.counts, p.x), (1, (1, 1), 0))

    def test_rounding_intersections_and_ties(self):
        core = [(0,1,7),(1,2,2),(2,3,1),(0,4,5),(4,2,4),(0,3,12)]
        for edges,x,bits,counts in (
            (core,F(1,15),5,(17,1,14)),
            ([(u,v,w*5) for u,v,w in core]+[(2,3,104)],F(29,445),5,(18,1,13)),
            ([(0,1,7),(0,2,7),(1,3,1),(2,3,2)],F(5,112),4,(9,7))):
            p = self.check_policy(Graph(5,edges),0,3)
            self.assertEqual((p.x,p.bits,p.counts),(x,bits,counts))
        parallel = core[:3]+[(0,2,10),(0,3,12),(2,3,16)]
        self.assertEqual(self.check_policy(Graph(4,parallel),0,3).x,F(2,65))

    def test_conservative_rounding_of_almost_equal_arms(self):
        n = 2**1200
        g = Graph(4, [(0, 1, n-1), (1, 3, 1), (0, 2, n), (2, 3, 1)])
        p = self.check_policy(g, 0, 3)
        self.assertEqual(p.x, F(n-3, 2*n*(n-1)))
        self.assertGreaterEqual(p.bits, 1199)

    def test_active_but_too_expensive_to_randomize(self):
        p = self.check_policy(Graph(3, [(0, 1, 3), (1, 2, 1), (0, 2, 6)]), 0, 2)
        self.assertEqual((p.bits, p.counts, p.x), (0, (1, 0), 0))

    def test_parallel_edges_loops_bridges_and_midpoint(self):
        g = Graph(5, [(0, 1, 1), (1, 1, 1), (2, 1, 1), (1, 2, 1),
                      (3, 2, 2), (0, 3, 5)])
        self.assertEqual(self.check_policy(g, 0, 3).groups, ())
        p = self.check_policy(Graph(4, [(1, 0, 1), (2, 1, 2)]), 0, 2)
        self.assertEqual((p.bits, p.counts), (0, (1,)))
        trivial = self.check_policy(g, 4, 4)
        self.assertEqual((trivial.paths, trivial.bits, trivial.counts), (((),), 0, (1,)))

    def test_multigraphs_with_rational_lengths(self):
        rng = Random(19271)
        for _ in range(40):
            n = rng.randrange(3, 9)
            edges = [(i, i+1, rng.randrange(1, 10)) for i in range(n-1)]
            edges.extend((rng.randrange(n), rng.randrange(n),
                          F(rng.randrange(1, 80), rng.randrange(1, 7)))
                         for _ in range(n))
            with self.subTest(edges=edges):
                self.check_policy(Graph(n, edges), 0, n-1)

    def test_invalid_draw_is_rejected_before_travel(self):
        g = shared_stem()
        p = build(g, 0, 4)
        for bad in (-1, 1 << p.bits, None, 0.0, False, F(1)):
            with self.subTest(draw=bad), self.assertRaises(ValueError):
                p.pick(bad)
            with self.subTest(draw=bad), self.assertRaises(ValueError):
                navigate(g, 0, 4, self.fail, bitsource=lambda n: bad, plan=p)

    def test_unreachable_invalid_vertex_or_wrong_plan(self):
        g = Graph(3, [(0, 1, 1)])
        for s, t in ((0, 2), (-1, 0), (True, 1), (0, 3)):
            with self.assertRaises(ValueError):
                build(g, s, t)
        p = build(g, 0, 1)
        for graph, s, t in ((Graph(3, [(0, 1, 1)]), 0, 1), (g, 1, 1), (g, 0, 0)):
            with self.assertRaises(ValueError):
                navigate(graph, s, t, self.fail, bitsource=lambda n: 0, plan=p)

    def test_build_on_demand_and_failure_outside_promise(self):
        g = Graph(2, [(0, 1, 1), (1, 0, 1), (0, 1, 3)])
        w = World(g, 0, 1, {0})
        self.assertIsNone(navigate(g, 0, 1, w.attempt, bitsource=lambda n: 0))
        self.assertEqual(w.log, [(0, False), (1, True)])
        w = World(g, 0, 1, {0, 1})
        with self.assertRaises(ValueError):
            navigate(g, 0, 1, w.attempt, bitsource=lambda n: 0)
        self.assertEqual(w.log, [(0, False), (1, False)])
        with self.assertRaises(ValueError):
            navigate(Graph(2, [(0, 1, 1)]), 0, 1, lambda e: False, bitsource=lambda n: 0)


if __name__ == "__main__":
    unittest.main()
