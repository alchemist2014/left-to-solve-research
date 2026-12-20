"""Black-box parity tests. Run from the project root with Python's unittest."""

from itertools import product
import os
from pathlib import Path
from random import Random
import subprocess
import tempfile
import unittest

from ctp.bridge import navigate
from ctp.graph import Graph, shortest
from ctp.sim import Action, World, audit, replay
from .splitmix import MASK, SplitMix64


RUNNER = Path(os.environ["CTP_RUNNER"]).absolute() if os.environ.get("CTP_RUNNER") else None


def reference(g, s, t, k, seed, blocked):
    world = World(g, s, t, blocked)
    navigate(g, s, t, world.attempt, k=k, bitsource=SplitMix64(seed))
    return world


def replay_splitmix(g, s, t, k, seed, log):
    def policy(graph, source, target, attempt, *, bitsource):
        navigate(graph, source, target, attempt, k=k, bitsource=SplitMix64(seed))
    replay(g, s, t, log, seed, strategy=policy)


def graph_text(g):
    return f"{g.n} {len(g.edges)}\n" + "".join(
        f"{u} {v} {w}\n" for u, v, w in g.edges)


def request(i, s, t, k, seed, blocked):
    return " ".join(map(str, (i, s, t, k, seed, len(blocked), *blocked))) + "\n"


class TestSplitMix(unittest.TestCase):
    def test_words(self):
        rng = SplitMix64(0)
        self.assertEqual(rng.getrandbits(0), 0)
        self.assertEqual(rng.getrandbits(64), 0xE220A8397B1DCDAF)
        self.assertEqual(rng.getrandbits(64), 0x6E789E6AA1B965F4)
        self.assertEqual(rng.getrandbits(8), 0x06)
        self.assertEqual(rng.getrandbits(16), 0xF88B)
        for invalid in (-1, MASK + 1, 1.1, True):
            with self.assertRaises(ValueError):
                SplitMix64(invalid)
        for invalid in (-1, 65, None, True):
            with self.assertRaises(ValueError):
                rng.getrandbits(invalid)


class TestFast(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if RUNNER is None or not RUNNER.is_file():
            raise FileNotFoundError(f"build the runner first or set CTP_RUNNER ({RUNNER})")
        cls.scratch = tempfile.TemporaryDirectory(dir=RUNNER.parent)
        cls.path = Path(cls.scratch.name, "graph.txt")

    @classmethod
    def tearDownClass(cls):
        cls.scratch.cleanup()

    def run_rows(self, graph, rows, *args, valid=True):
        self.path.write_text(graph)
        completed = subprocess.run([RUNNER, self.path, *args], input=rows, text=True,
                                   capture_output=True, timeout=90)
        if valid:
            self.assertEqual(completed.returncode, 0, completed.stderr)
            self.assertEqual(completed.stderr, "")
        else:
            self.assertNotEqual(completed.returncode, 0)
            self.assertTrue(completed.stderr)
            self.assertEqual(completed.stdout, "")
        return completed.stdout

    def check(self, g, cases):
        cases = list(cases)
        rows = "".join(request(MASK - i, *case) for i, case in enumerate(cases))
        graph = graph_text(g)
        lines = self.run_rows(graph, rows, "--trace").splitlines()
        self.assertEqual(len(lines), len(cases))
        expected = []
        for i, (line, case) in enumerate(zip(lines, cases)):
            s, t, k, seed, blocked = case
            world = reference(g, *case)
            ident, cost, count, steps, *tape = map(int, line.split(" "))
            log = [Action(abs(a) - 1, a > 0) for a in tape]
            self.assertEqual(log, world.log, (g.edges[:20], i, case))
            self.assertEqual((ident, cost, count, steps),
                             (MASK - i, world.length, sum(not ok for _, ok in world.log),
                              len(world.log)))
            for actions in (world.log, log):
                self.assertEqual(audit(g, s, t, blocked, actions), cost)
                replay_splitmix(g, s, t, k, seed, actions)
            expected.append(f"{ident} {cost} {count} {steps}\n")
        self.assertEqual(self.run_rows(graph, rows), "".join(expected))
        return lines

    def test_frozen_support_and_gate_rewind(self):
        paired = Graph(6, [(2,1,1),(2,3,1),(3,0,2),(1,0,2),(5,2,29),(5,1,33),
                           (5,4,32),(4,0,4)])
        old = Graph(6, [(5,1,31),(1,2,1),(2,0,2),(2,3,5),(3,0,9),(5,4,34),(4,0,5)])
        gates = Graph(10, [(9,1,31),(1,2,1),(1,3,1),(3,2,1),(2,4,1),(4,5,2),
                           (5,6,1),(6,0,1),(5,7,4),(7,0,5),(9,8,34),(8,0,5)])
        replaced = Graph(4, [(3,1,32),(1,2,2),(2,0,2),(3,2,29)])
        fixtures = [
            (paired, (0, 2, 3), 19, 162, [5,-1,2,-3,2,5,6,-4,6,7,8]),
            (old, (2, 4), 0, 113, [1,2,-3,4,-5,4,2,1,6,7]),
            (old, (2,), 0, 46, [1,2,-3,4,5]),
            (gates, (1, 7), 3, 47, [1,-2,3,4,5,6,7,-8,7,9,10]),
            (gates, (1, 7, 9), 3, 121, [1,-2,3,4,5,6,7,-8,7,9,-10,9,6,5,4,3,1,11,12]),
            (replaced, (1,), 0, 31, [4,3]),
        ]
        for g, blocked, seed, cost, tape in fixtures:
            cases = [(g.n-1, 0, len(blocked)+1, i, blocked) for i in range(40)]
            line = self.check(g, cases)[seed]
            self.assertEqual(list(map(int, line.split()))[1:],
                             [cost, sum(a < 0 for a in tape), len(tape), *tape])

    def test_small_all_states(self):
        # Every hidden subset, reachable ordered pair, and legal k up to m.
        rng = Random(20261219)
        for n, m in ((2,4), (3,5), (4,6), (4,7), (5,7)):
            edges = [(u, u-1, rng.choice((1, 2, 8))) for u in range(1, n)]
            edges.extend((rng.randrange(n), rng.randrange(n), rng.choice((1, 2, 8)))
                         for _ in range(m-len(edges)))
            rng.shuffle(edges)
            g = Graph(n, edges)
            cases = []
            for mask in range(1 << m):
                failed = tuple(e for e in range(m) if mask >> e & 1)
                for s in range(n):
                    targets = shortest(g, s, set(failed)).dist
                    for t, k in product(targets, range(len(failed), m+1)):
                        cases.append((s, t, k, rng.getrandbits(64), failed))
            rng.shuffle(cases)
            self.check(g, cases)

    def test_mixed_requests(self):
        rng = Random(714)
        for n in (8, 23, 60):
            # A surviving cycle with random chords, ties, and parallel copies.
            m = 5*n
            edges = [(u, (u+1) % n, 11) for u in range(n)]
            edges += [(rng.randrange(n), rng.randrange(n), rng.randrange(1, 13))
                      for _ in range(m-n)]
            cases = []
            for _ in range(160):
                failed = rng.sample(range(n, m), rng.randrange(0, 4*n + 1))
                cases.append((*rng.sample(range(n), 2), rng.randint(len(failed), 2*m),
                              rng.getrandbits(64), failed))
            self.check(Graph(n, edges), cases)

    def test_equal_paths_zero_budget_and_scaling(self):
        # Vertex order resolves ties ahead of adjacency order. Edge order
        # resolves parallel ties. Very large jumps require exact cap advances.
        self.check(Graph(1, []), [(0, 0, 0, 0, ()), (0, 0, MASK, MASK, ())])
        for scale in (1, 2**54 + 3):
            g = Graph(4, [(0,2,scale),(2,3,scale),(1,0,scale),(1,3,scale),
                          (0,1,scale),(2,2,scale)])
            cases = [(s, t, k, seed, ()) for s, t, k, seed in
                     product((0,3), (0,3), (0,1,20), (0,1,MASK))]
            self.check(g, cases)
        self.check(Graph(2, [(1,0,1), (0,1,10**18)]),
                   [(0, 1, k, seed, (0,)) for k, seed in product((1,2), (0,1,MASK))])

    def test_exact_cap_boundaries(self):
        # The rounded integer roots place the second path just inside the
        # first phase. Add one unit and only the direct edge is eligible.
        d = 100000000000000003
        for seed, limit in ((1, 117697215080261233), (7326, d)):
            for extra in (0, 1):
                g = Graph(3, [(0,2,d), (0,1,limit-1+extra), (1,2,1)])
                line, = self.check(g, [(0, 2, 1, seed, ())])
                self.assertEqual(list(map(int, line.split()))[4:], [1] if extra else [2,3])
        # Here floor(3L/4) = 7 whereas floor(3 floor(L)/4) = 6.
        g = Graph(5, [(0,1,7),(1,4,2),(0,2,7),(2,4,3),(1,2,1),(0,3,8),(3,4,1)])
        line, = self.check(g, [(0, 4, 2, 15566, ())])
        self.assertEqual(list(map(int, line.split()))[4:], [1,2])

    def test_unbounded_walk_cost(self):
        # Repeated backtracking can make the total exceed 64 bits even
        # when the whole graph fits the distance limit.
        w = 2 * 10**18
        g = Graph(4, [(0, 1, w)] + [(1, 2, 1)] * 8 + [(2, 3, w)])
        line, = self.check(g, [(0, 3, 7, MASK, tuple(range(1, 8)))])
        self.assertEqual(int(line.split()[1]), 16*w + 1)

    def test_iterative_dfs(self):
        n = 40000
        self.check(Graph(n, [(u, u+1, 1) for u in range(n-1)]),
                   [(0, n-1, 8, MASK, ()), (n-1, 0, 0, 0, ())])

    def test_malformed(self):
        graph = "2 2\n0 1 2\n1 0 4\n"
        for row in ("\n", "1 0 1 0 0\n", "-1 0 1 0 0 0\n", "0 1 2 0 0 0\n",
                    "0 2 1 0 0 0\n", "1 0 1 0 -1 0\n", "1 0 1 -1 0 0\n",
                    "1 0 1 0 0 1 0\n", "1 0 1 1 0 1 2\n", "1 0 1 2 0 2 0 0\n",
                    "1 0 1 2 0 2 0 1\n", "1 0 1 1 0 1\n", "1 0 1 2 0 0 junk\n",
                    f"{MASK+1} 0 1 0 0 0\n", f"0 0 1 0 {MASK+1} 0\n"):
            self.run_rows(graph, row, valid=False)
        for bad in ("", "0 0\n", "-1 0\n", "2 -1\n", "2 1\n", "2 2\n0 1 1\n",
                    "2 1\n0 1 0\n", "2 1\n0 1 -1\n", "2 1\n0 2 1\n",
                    "2 1\n0 1 1.5\n", f"2 1\n0 1 {1 << 62}\n", graph + "0 0 1\n"):
            self.run_rows(bad, "", valid=False)
        self.run_rows(graph, "", "--unknown", valid=False)


if __name__ == "__main__":
    unittest.main()
