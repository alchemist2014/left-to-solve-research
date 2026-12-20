"""Small exact tests for the shared-report cover and bound certificates."""
import importlib.util
import itertools
import random
import unittest

from experiments.shared.model import Map, Options, min_cover


class Covers(unittest.TestCase):
    def test_span_includes_gaps_and_singletons(self):
        self.assertEqual(min_cover([3, 6, 3], {0, 2}, 12), [(0, 3)])
        self.assertEqual(min_cover([3, 6, 3], {0, 2}, 11), [(0, 1), (2, 1)])
        self.assertEqual(min_cover([3, 99, 4], {0, 1, 2}, 7), [(0, 1), (1, 1), (2, 1)])
        self.assertEqual(min_cover([3, 6, 3], {2, 1}, 0), [(1, 1), (2, 1)])
        self.assertEqual(min_cover([6, 6], set(), None), [])

    def test_exhaustive(self):
        # Independent subset dynamic program over all offered intervals.
        for lens in itertools.product((1, 3, 6), repeat=4):
            for cap in (0, 4, 6, 10, None):
                valid = [((j-i == 1 or cap is None or sum(lens[i:j]) <= cap),
                          sum(1 << k for k in range(i,j)))
                         for i in range(4) for j in range(i+1,5)]
                opt = [0] * 16
                for request in range(1,16):
                    opt[request] = 1 + min(opt[request & ~r] for ok,r in valid
                                         if ok and r & request)
                    points = {k for k in range(4) if request & (1 << k)}
                    intervals = min_cover(lens, points, cap)
                    self.assertEqual(len(intervals), opt[request])
                    self.assertLessEqual(points, {x for lo,n in intervals
                                                   for x in range(lo,lo+n)})
                    self.assertTrue(all(n==1 or cap is None or sum(lens[i:i+n])<=cap
                                        for i,n in intervals))

    def test_opposite_directions(self):
        table = Map([(0,1,2,3), (4,)], [(0,0), (0,1), (1,0)], [10,5,5,10,30])
        spec = [[(0,2)], [(1,2)], [(0,3), (2,1)]]
        for radius, total in [(0,4),(30,1),(29,2),(None,1)]:
            m = Options(table, spec, radius)
            self.assertEqual(min(state.cost for state in m.by_chain[0]
                                 if len(state.rows)==3), total)
        self.assertEqual(table.ids([(0,2,2),(1,0,1)], 20), {2,3,4})
        for malformed in ([(-1,0,1)], [(0,-1,1)], [(0,4,1)], [(0,0,0)], [(0,2,2)]):
            with self.assertRaises(ValueError):
                table.ids(malformed, 10)

    def test_bad_levels(self):
        table = Map([(0,1)], [(0,0)], [1,2])
        for wrong in ([],[(0,0)],[(0,1),(0,2)],[(0,3)],[(-1,1)],[(0,True)]):
            with self.assertRaises(ValueError):
                Options(table, [wrong], 0)


@unittest.skipUnless(importlib.util.find_spec("scipy"), "discovery uses scipy")
class Exact(unittest.TestCase):
    def test_branching(self):
        from experiments.shared.master import solve, certify, verify
        chains = [(k,) for k in range(4)]
        table = Map(chains, [(k,0) for k in range(4)], [2]*4)
        spec = [[(a,1),(b,1)] for a,b in itertools.combinations(range(4),2)]
        m = Options(table, spec, 0)
        plan = solve(m)
        self.assertEqual(len(plan),3)
        tree = certify(m,3)
        self.assertTrue(verify(m,3,tree))
        self.assertFalse(verify(m,4,tree))
        self.assertEqual(tree[0],"chain")
        self.assertFalse(verify(m,3,[tree[0], tree[1], tree[2][1:]]))

    def test_small_panels(self):
        from experiments.shared.master import solve, certify, verify
        rng = random.Random(9871)
        table = Map([(0,1),(2,3),(4,5)], [(a,b) for a in range(3)
                     for b in (0,1)], [1,2,1,2,1,2])
        for _ in range(24):
            spec = [[(a,rng.randint(1,2)) for a in rng.sample(range(6),rng.randint(1,4))]
                    for row in range(rng.randint(3,9))]
            for cap in (0,3):
                m = Options(table, spec, cap)
                def hit(paid,a,k):
                    ch = table.chains[a//2][::(-1 if a%2 else 1)]
                    return set(ch[-k:]) <= paid
                def valid(paid):
                    return all(any(hit(paid,a,k) for a,k in row) for row in spec)
                plans = [{a for a in range(6) if mask & (1<<a)} for mask in range(64)]
                expected = min(len({x//2 if cap else x for x in p})
                               for p in plans if valid(p))
                sol = solve(m)
                self.assertTrue(valid(table.ids(sol, cap)))
                self.assertEqual(expected,len(sol))
                cert = certify(m,expected)
                self.assertTrue(verify(m,expected,cert))
                self.assertFalse(verify(m,expected+1,cert))
