"""Independent directed oracle based on deleting one physical link at a time."""

from functools import lru_cache
from heapq import heappop, heappush
from itertools import permutations, product
import os
from pathlib import Path
from random import Random
import subprocess
import tempfile
import unittest


RUNNER = Path(os.environ["CTP_DIRECT_RUNNER"]).absolute() if os.environ.get("CTP_DIRECT_RUNNER") else None
MODES = (0, 100000, -1)
LENGTH_MODES = {-2: (4, 1), -3: (1, 1), -4: (1, 4)}
ALL_MODES = MODES + tuple(LENGTH_MODES)
MAX_ID = (1 << 64) - 1


class Oracle:
    def __init__(self, n, edges):
        self.n = n
        self.edges = edges
        self.incoming = [[] for _ in range(n)]
        self.incident = [set() for _ in range(n)]
        for e, (u, v, w, forward, reverse) in enumerate(edges):
            self.incident[u].add(e)
            self.incident[v].add(e)
            if forward:
                self.incoming[v].append((u, w, e))
            if reverse:
                self.incoming[u].append((v, w, e))

    def reachable(self, t, known):
        reached = {t}
        stack = [t]
        while stack:
            for x, _, e in self.incoming[stack.pop()]:
                if e not in known and x not in reached:
                    reached.add(x)
                    stack.append(x)
        return reached

    @lru_cache(256)
    def labels(self, t, known, mode):
        reached = self.reachable(t, known)
        mandatory = [set() for _ in range(self.n)]
        for e in set(range(len(self.edges))) - known:
            for v in reached - self.reachable(t, known | {e}):
                mandatory[v].add(e)
        dist = {t: (0, 0)}
        pred = {}
        queue = [(0, 0, t)]
        while queue:
            h, d, v = heappop(queue)
            if (h, d) != dist[v]:
                continue
            for u, w, e in self.incoming[v]:
                if e in known:
                    continue
                critical = int(e in mandatory[u])
                if mode in LENGTH_MODES:
                    base, extra = LENGTH_MODES[mode]
                    key = (0, d + w * (base + extra * critical))
                else:
                    key = (h + critical, d+w) if mode == -1 else (0, d+w+mode*critical)
                if u not in dist or key < dist[u]:
                    dist[u] = key
                    pred[u] = (e, v)
                    heappush(queue, (*key, u))
        return pred, mandatory

    def walk(self, s, t, k, mode, advance, failed):
        hidden = set(failed)
        seen = set()
        steps, checks = [], []
        pos, cost = s, 0
        while pos != t:
            seen |= self.incident[pos]
            known = frozenset(seen & hidden)
            exact = len(known) == k
            pred, mandatory = self.labels(t, known, 0 if exact else mode)
            if pos not in pred:
                if pos in self.reachable(t, hidden):
                    raise AssertionError("false stranding")
                return -1, steps, checks
            e, nxt = pred[pos]
            if advance and not exact:
                # Identify the query order by walking the chosen path, using
                # deletion-defined mandatory sets independent of dominators.
                needed = mandatory[nxt] - mandatory[pos] - seen
                v = nxt
                while v != t and needed:
                    edge, v = pred[v]
                    if edge in needed:
                        needed.remove(edge)
                        seen.add(edge)
                        checks.append((pos, edge))
                        if edge in hidden:
                            break
                if seen & hidden != known:
                    continue
                if needed:
                    raise AssertionError("missing mandatory link on path")
            if e in hidden:
                raise AssertionError("attempted an incident blockage")
            cost += self.edges[e][2]
            steps.append(e)
            pos = nxt
        return cost, steps, checks


def graph_text(n, edges):
    return f"{n} {len(edges)}\n" + "".join(" ".join(map(str, edge)) + "\n" for edge in edges)


def request(i, s, t, k, mode, advance, failed):
    return " ".join(map(str, (i, s, t, k, mode, advance, len(failed), *failed))) + "\n"


def answer(i, cost, steps, checks):
    return " ".join(map(str, (i, cost, len(steps), *steps, len(checks),
                              *(x for pair in checks for x in pair))))


class TestRunner(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if RUNNER is None or not RUNNER.is_file():
            raise FileNotFoundError(f"build {RUNNER} first or set CTP_DIRECT_RUNNER")
        cls.scratch = tempfile.TemporaryDirectory(dir=RUNNER.parent)
        cls.path = Path(cls.scratch.name, "directed.txt")

    @classmethod
    def tearDownClass(cls):
        cls.scratch.cleanup()

    def submit(self, text, rows, valid=True):
        self.path.write_text(text)
        result = subprocess.run([RUNNER, self.path], text=True, input=rows,
                                capture_output=True, timeout=120)
        if valid:
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stderr, "")
        else:
            self.assertNotEqual(result.returncode, 0)
            self.assertTrue(result.stderr)
            self.assertEqual(result.stdout, "")
        return result.stdout.splitlines()

    def check(self, n, edges, cases):
        oracle = Oracle(n, edges)
        rows = "".join(request(MAX_ID-i, *case) for i, case in enumerate(cases))
        result = self.submit(graph_text(n, edges), rows)
        self.assertEqual(len(result), len(cases))
        for i, (case, line) in enumerate(zip(cases, result)):
            expected = oracle.walk(*case)
            self.assertEqual(line, answer(MAX_ID-i, *expected), (edges, i, case))
        oracle.labels.cache_clear()
        return result

    def test_all_three_vertex_flags_and_failures(self):
        for flags in product(range(4), repeat=3):
            edges = [(u, v, w, f & 1, f >> 1)
                     for (u, v, w), f in zip(((0,1,2),(2,0,1),(1,2,1)), flags)]
            cases = []
            for t, mask in product(range(3), range(8)):
                failed = tuple(e for e in range(3) if mask >> e & 1)
                for s, k, mode, advance in product(range(3), (len(failed), 3), ALL_MODES, (0,1)):
                    cases.append((s, t, k, mode, advance, failed))
            self.check(3, edges, cases)

    def test_query_order_and_stranding(self):
        # The first move would make three links mandatory. A remote
        # discovery changes the alternatives before leaving the source.
        edges = [(0,1,1,1,0), (1,2,1,1,0), (2,3,1,1,0), (3,4,1,1,0),
                 (0,5,5,1,0), (5,4,5,1,0), (4,6,1,1,0),
                 (0,7,7,1,0), (7,4,7,1,0)]
        cases = [(0,6,2,0,1,(2,)), (0,6,2,0,0,(2,)), (0,6,1,0,1,(2,)),
                 (0,6,2,0,1,(1,5)), (0,6,88,0,1,())]
        got = self.check(8, edges, cases)
        self.assertEqual(got[0], answer(MAX_ID, 11, [4,5,6], [(0,1),(0,2),(0,5)]))
        self.assertEqual(got[1], answer(MAX_ID-1, -1, [0,1], []))
        self.assertEqual(got[2], answer(MAX_ID-2, 11, [4,5,6], [(0,1),(0,2)]))

    def test_empty_graph_and_stranded_start(self):
        cases = [(s, 0, 88, mode, a, ()) for s, mode, a in product((0,1), ALL_MODES, (0,1))]
        self.check(2, [], cases)

    def test_outside_subtree_parallel_and_incident(self):
        edges = [(0,1,1,1,0), (1,2,2,1,1), (2,1,2,1,1), (2,3,1,1,0),
                 (0,3,500000,1,0), (1,1,1,1,1), (4,0,1,1,0), (4,0,1,0,0)]
        cases = []
        for failed in ((), (6,), (7,), (1,2), (5,3), (2,6,7), (3,4)):
            for s, k, mode, advance in product(range(5), (len(failed), 88), ALL_MODES, (0,1)):
                cases.append((s, 3, k, mode, advance, failed))
        self.check(5, edges, cases)

    def test_ratio_of_distance_to_toll_and_ties(self):
        for length in (3, 100001, 100002, 100003, 10**15):
            edges = [(0,2,1,1,0), (2,3,1,1,0), (0,3,length,1,0),
                     (0,1,1,1,0), (1,3,1,1,0)]
            self.check(4, edges, [(0,3,k,mode,a,failed)
                                  for k, mode, a, failed in product((1,2), MODES, (0,1),
                                                                    ((),(0,),(1,),(2,),(3,)))])

    def test_random_multigraphs(self):
        rng = Random(721992)
        for n in (4, 5, 8, 17, 33):
            edges = [(x, (x+1) % n, rng.randint(1, 10), 1, 0) for x in range(n)]
            for _ in range(2*n):
                u, v = rng.randrange(n), rng.randrange(n)
                edges.append((u, v, rng.choice((1, 10, 100000, 200001)),
                              rng.randrange(2), rng.randrange(2)))
            cases = []
            for _ in range(100):
                s, t = rng.sample(range(n), 2)
                failed = tuple(rng.sample(range(len(edges)), rng.randrange(n+1)))
                for k, mode, a in product((len(failed), 88), ALL_MODES, (0,1)):
                    cases.append((s, t, k, mode, a, failed))
            rng.shuffle(cases)
            self.check(n, edges, cases)

    def test_length_penalties_ties_and_overflow(self):
        # On the indirect path exactly 100 cm is critical. At each threshold
        # the direct predecessor wins by strict first relaxation.
        for mode, threshold in ((-2, 126), (-3, 201), (-4, 501)):
            for direct in (threshold-1, threshold, threshold+1):
                edges = [(0,1,1,1,0), (1,2,100,1,0), (0,2,direct,1,0)]
                got = self.check(3, edges, [(0,2,1,mode,1,()), (0,2,0,mode,1,())])
                expected = ((direct, [2], []) if direct <= threshold
                            else (101, [0,1], [(0,1)]))
                self.assertEqual(got[0], answer(MAX_ID, *expected))
                self.assertEqual(got[1], answer(MAX_ID-1, 101, [0,1], []))
        # A factor of five makes the last link's score reach or exceed the
        # 64-bit sentinel. All reported costs still use actual centimetres.
        for length in (MAX_ID//5, MAX_ID//5+1, (1 << 62)-200):
            edges = [(0,1,100,1,0),(0,2,20,1,0),(2,1,1,1,0),(1,3,length,1,0)]
            self.check(4, edges, [(0,3,88,mode,a,()) for mode,a in product(ALL_MODES, (0,1))])

    def test_iterative_long_chain(self):
        n = 40000
        edges = [(u, u+1, 1, 1, 1) for u in range(n-1)]
        rows = request(0, 0, n-1, 88, -1, 1, ())
        self.assertEqual(self.submit(graph_text(n, edges), rows),
                         [answer(0, n-1, range(n-1), [])])

    def test_python_parity_across_targets(self):
        from ctp.directed_world import Trip
        from ctp.graph import Graph
        from ctp.mandatory import Forecast, Network, travel

        n = 2048
        rng = Random(8821)
        edges = [(i, (i+1) % n, 10, 1, int(i % 5 != 0)) for i in range(n)]
        edges.extend((rng.randrange(n), rng.randrange(n), rng.choice((1, 9, 200000)), 1,
                      rng.randrange(2)) for _ in range(n//3))
        net = Network(Graph(n, [e[:3] for e in edges]), [e[3:] for e in edges])

        @lru_cache(12)
        def forecast(t, known):
            return Forecast(net, t, known)

        rows = []
        expected = []
        for t in (500, 3, 500):
            for idx in range(14):
                s = rng.randrange(512, n)
                failures = () if idx == 0 else (s-1, s, rng.randrange(511))
                for mode, a in product(ALL_MODES, (0, 1)):
                    i = len(rows)
                    rows.append(request(i, s, t, 88, mode, a, failures))
                    w = Trip(net, s, failures)
                    exposure = {-2: (1,4), -3: (1,1), -4: (4,1)}.get(mode)
                    done = travel(net, s, t, w.local, w.step, w.check if a else None,
                                  penalty=None if mode == -1 else max(0, mode), k=88,
                                  exposure=exposure,
                                  forecasts=lambda known: forecast(t, known))
                    expected.append(answer(i, w.cost if done else -1, w.steps, w.checks))
        self.assertEqual(self.submit(graph_text(n, edges), "".join(rows)), expected)

    def test_invalid_input(self):
        graph = "2 1\n0 1 1 1 0\n"
        for bad in ("", "0 0\n", "2 1\n", "2 1\n0 1 0 1 0\n", "2 1\n0 2 1 1 0\n",
                    f"2 1\n0 1 {1 << 62} 1 0\n",
                    "2 1\n0 1 1 2 0\n", "2 1\n0 1 1 0 -1\n", graph+"1 0 1 1 1\n"):
            self.submit(bad, "", valid=False)
        for bad in ("\n", "1 0 1 1 0 2 0\n", "0 1 2 1 0 0 0\n", "0 0 1 1 5 0 0\n",
                    "0 0 1 1 -5 0 0\n",
                    "0 1 0 -1 0 0 0\n", "0 0 1 0 0 0 1 0\n", "0 0 1 1 0 0 1 1\n",
                    "0 0 1 1 0 0 0 extra\n", f"{MAX_ID+1} 0 1 1 0 0 0\n"):
            self.submit(graph, bad, valid=False)
        self.submit("2 2\n0 1 1 1 0\n0 1 2 1 1\n", "1 0 1 2 0 0 2 1 1\n", valid=False)


if __name__ == "__main__":
    unittest.main()
