"""Independent finite games on physical links, without chain or order reductions."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, count, permutations
import unittest


def chains(*specs):
    """Expand (tail, head, mask, ...) rows into unit segments with sparse raw IDs."""
    ids = count(91, 7)
    return [(u, v, [(next(ids), 1, mask) for mask in masks]) for u, v, *masks in specs]


def tiny_panels():
    pair = {102: 0, 5: 1}
    # Three parallel links, hence no losses with up to two failures.
    yield pair, chains((0, 1, 3), (0, 1, 3), (0, 1, 3))
    # Both overlapping two-position intervals are available at cap 2.
    yield pair, chains((0, 1, 3, 3, 3), (0, 1, 3, 3, 3))
    # Same-chain failures, a partially reversible prefix, a dead end and a blocked turn.
    yield pair, chains((0, 1, 3, 1, 3), (0, 1, 2, 3), (0, 2, 3), (0, 1, 1, 2))
    # Single cuts for one trip can belong to minimal double cuts for another.
    yield {107: 2, 42: 0, 13: 1}, chains((0, 1, 1), (1, 2, 1), (0, 2, 1, 3), (2, 0, 1))
    # Identical single losses on 1->0 and 2->1. Only 1->0 participates in the
    # double cut with 3->0. Redundant returns keep other statuses irrelevant.
    yield {47: 2, 31: 0, 83: 3}, chains((1, 0, 1), (2, 1, 1), (3, 0, 1),
                                       *[(3, 1, 1)] * 2, *[(0, 2, 1)] * 3, *[(0, 3, 1)] * 3)
    # An oversize step before two possible overlapping reports of length two.
    yield pair, [(0, 1, [(22, 5, 3), (3, 1, 3), (51, 1, 3), (27, 1, 3)]),
                 (1, 0, [(17, 1, 3), (58, 1, 3)])]
    # Two independent pairs of parallel links. Reports can interleave the two pairs.
    yield {11: 0, 33: 2}, chains((0, 1, 3, 3, 3), (0, 1, 3),
                                 (1, 2, 3, 3, 3), (1, 2, 3))


def intervals(roads, cap):
    """Every legal report, including non-maximal and overlapping ones."""
    choices = {}
    for e, (_, _, steps) in enumerate(roads):
        for start in range(len(steps)):
            for length in range(1, len(steps) - start + 1):
                part = steps[start:start + length]
                if length == 1 or cap in (None, -1) or sum(cm for _, cm, _ in part) <= cap:
                    choices[e, start, length] = frozenset(raw for raw, _, _ in part)
    return choices


class Physical:
    def __init__(self, roads, sites, limit=2):
        self.trips = list(permutations(sorted(sites), 2))
        self.positions = {}
        self.incident = defaultdict(set)
        graph = defaultdict(list)
        for e, (u, v, steps) in enumerate(roads):
            for j, (raw, _, mask) in enumerate(steps):
                x = u if j == 0 else (e, j)
                y = v if j + 1 == len(steps) else (e, j + 1)
                self.positions[raw] = (e, j)
                self.incident[x].add(raw)
                self.incident[y].add(raw)
                if mask & 1:
                    graph[x].append((y, raw))
                if mask & 2:
                    graph[y].append((x, raw))

        def losses(failed):
            reached = {}
            for s, source in sites.items():
                reached[s] = {source}
                stack = [source]
                while stack:
                    x = stack.pop()
                    for y, raw in graph[x]:
                        if raw not in failed and y not in reached[s]:
                            reached[s].add(y)
                            stack.append(y)
            return sum(1 << i for i, (s, t) in enumerate(self.trips)
                       if sites[t] not in reached[s])

        self.outputs = {frozenset(failed): losses(failed) for k in range(limit + 1)
                        for failed in combinations(self.positions, k)}
        self.sites = sites

    def labels(self):
        """Count only newly lost trips when two distinct physical segments close."""
        if self.outputs[frozenset()]:
            raise ValueError('disconnected clear panel')
        single, double = {}, {}
        for world, loss in self.outputs.items():
            if not loss:
                continue
            if len(world) == 1:
                raw, = world
                single[self.positions[raw][0]] = loss
            else:
                a, b = world
                residual = loss & ~(self.outputs[frozenset([a])] | self.outputs[frozenset([b])])
                if residual:
                    e, f = sorted((self.positions[a][0], self.positions[b][0]))
                    double[e, f] = residual
        # Check *every* raw position, including two closures on the same chain.
        for world, loss in self.outputs.items():
            disabled = {self.positions[r][0] for r in world}
            prediction = double.get(tuple(sorted(disabled)), 0)
            for e in disabled:
                prediction |= single.get(e, 0)
            if prediction != loss:
                raise AssertionError((world, prediction, loss))
        return single, double

    def sufficient(self, reports, local):
        """Do all requested answers agree within every observation class?"""
        for i, (s, _) in enumerate(self.trips):
            known = self.incident[self.sites[s]] if local else set()
            classes = {}
            for world, output in self.outputs.items():
                signature = (world & known, tuple(bool(world & report) for report in reports))
                bit = (output >> i) & 1
                if classes.setdefault(signature, bit) != bit:
                    return False
        return True

    def fixed_cost(self, choices, local):
        return next(k for k in range(len(choices) + 1)
                    if any(self.sufficient(chosen, local) for chosen in combinations(choices, k)))


def decision_depth(outputs, choices):
    """Complete minimax recursion on worlds consistent with the transcript so far."""
    classes = defaultdict(int)
    for i, output in enumerate(outputs.values()):
        classes[output] |= 1 << i
    equal = [classes[value] for value in outputs.values()]
    negatives = [sum(1 << i for i, world in enumerate(outputs) if world & report)
                 for report in choices]

    @lru_cache(None)
    def cost(worlds):
        first = (worlds & -worlds).bit_length() - 1
        if worlds & ~equal[first] == 0:
            return 0
        splits = {worlds & q for q in negatives} - {0, worlds}
        return 1 + min(max(cost(child), cost(worlds ^ child)) for child in splits)

    return cost((1 << len(outputs)) - 1)


class Oracle(unittest.TestCase):
    def test_parallel_pairs(self):
        sites, roads = list(tiny_panels())[-1]
        panel = Physical(roads, sites)
        self.assertEqual(panel.labels(), ({}, {(0, 1): 3, (2, 3): 3}))
        self.assertEqual(len(panel.outputs), 37)
        choices = intervals(roads, 2)
        self.assertEqual(len(choices), 12)
        self.assertTrue(choices[0, 0, 2] & choices[0, 1, 2])
        self.assertEqual(panel.fixed_cost(choices.values(), False), 6)
        self.assertEqual(decision_depth(panel.outputs, choices.values()), 4)

    def test_own_source_only(self):
        roads = chains((0, 1, 1, 1), (1, 0, 1, 1))
        panel = Physical(roads, {2: 0, 3: 1}, 1)
        choices = intervals(roads, 0)
        self.assertEqual(panel.labels(), ({0: 1, 1: 2}, {}))
        self.assertEqual(panel.fixed_cost(choices.values(), True), 2)
        self.assertEqual(panel.fixed_cost(choices.values(), False), 4)
