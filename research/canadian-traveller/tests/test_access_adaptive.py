"""Check adaptive certificates against unrestricted binary decision trees."""
from itertools import combinations, permutations
from random import Random
import unittest

from experiments.access.adaptive import followups, score, solve
from tests.test_access_oracle import Physical, decision_depth, intervals, tiny_panels


def covers(roads, choices):
    """One cheapest complete list per chain, found by testing subsets of reports."""
    result = {}
    for e, (_, _, steps) in enumerate(roads):
        ids = {raw for raw, _, _ in steps}
        options = [q for (f, _, _), q in choices.items() if f == e]
        result[e] = next(group for k in range(1, len(steps) + 1)
                         for group in combinations(options, k) if ids == set().union(*group))
    return result


def constrained_depth(outputs, choices, blocks, order):
    """Force the all-clear transcript, then solve each negative branch from scratch."""
    depth = worst = 0
    remaining = outputs
    for e in order:
        for query in blocks[e]:
            depth += 1
            negative = {w: y for w, y in remaining.items() if w & query}
            remaining = {w: y for w, y in remaining.items() if not w & query}
            if negative:
                worst = max(worst, depth + decision_depth(negative, choices))
    if len(set(remaining.values())) != 1:
        return None
    return max(depth, worst)


def unit_game(weights, singles, doubles):
    """Abstract weighted instance realized with one report per unit of weight."""
    blocks = {e: [frozenset([(e, j)]) for j in range(w)] for e, w in weights.items()}
    choices = [q for block in blocks.values() for q in block]
    positions = set().union(*choices)
    outputs = {}
    for k in (0, 1, 2):
        for failures in combinations(positions, k):
            disabled = {e for e, _ in failures}
            result = doubles.get(tuple(sorted(disabled)), 0)
            for e in disabled:
                result |= singles.get(e, 0)
            outputs[frozenset(failures)] = result
    return outputs, choices, blocks


class Adaptive(unittest.TestCase):
    def compare(self, weights, singles, doubles, game):
        outputs, choices, blocks = game
        optimum = decision_depth(outputs, choices)
        lower, order = solve(weights, singles, doubles)
        self.assertIs(type(lower), int)
        self.assertEqual(lower, optimum)
        self.assertEqual(score(weights, singles, doubles, order), optimum)
        self.assertEqual(constrained_depth(outputs, choices, blocks, order), optimum)

    def test_empty(self):
        lower, order = solve({}, {}, {})
        self.assertEqual(lower, 0)
        self.assertFalse(order)
        self.assertEqual(score({}, {}, {}, order), 0)
        self.compare({47: 1, 111: 2}, {}, {}, unit_game({47: 1, 111: 2}, {}, {}))

    def test_two_disjoint_double_cuts(self):
        weights = dict.fromkeys(range(4), 1)
        doubles = {(0, 1): 1, (2, 3): 2}
        lower, order = solve(weights, {}, doubles)
        self.assertEqual(lower, 3)
        self.assertEqual(score(weights, {}, doubles, order), 3)
        self.assertEqual(score(weights, {}, doubles, [0, 2]), 3)
        self.assertEqual(score(weights, {}, doubles, [0, 1, 2]), 4)
        for bad in ([0], [0, 0, 2], [0, 2, 4]):
            with self.subTest(order=bad), self.assertRaises(ValueError):
                score(weights, {}, doubles, bad)

    def test_physical_worlds_with_overlaps_and_interleaving(self):
        for sites, roads in tiny_panels():
            panel = Physical(roads, sites)
            a, b = panel.labels()
            for cap in (0, 2, -1):
                with self.subTest(roads=roads, cap=cap):
                    choices = intervals(roads, cap)
                    blocks = covers(roads, choices)
                    weights = {e: len(block) for e, block in blocks.items()}
                    self.compare(weights, a, b, (panel.outputs, choices.values(), blocks))

    def test_followups_match_changes_under_a_second_physical_failure(self):
        for sites, roads in tiny_panels():
            panel = Physical(roads, sites)
            weights = {e: len(steps) for e, (_, _, steps) in enumerate(roads)}
            after = followups(weights, *panel.labels())
            for raw, (e, _) in panel.positions.items():
                with self.subTest(roads=roads, raw=raw):
                    loss = panel.outputs[frozenset([raw])]
                    changed = {f for other, (f, _) in panel.positions.items()
                               if panel.outputs[frozenset([raw, other])] != loss}
                    self.assertEqual(after[e], changed)

    def test_all_unweighted_double_cut_graphs_on_five_vertices(self):
        weights = dict.fromkeys(range(5), 1)
        edges = list(combinations(weights, 2))
        for mask in range(1 << len(edges)):
            doubles = {pair: 1 << i for i, pair in enumerate(edges) if mask & (1 << i)}
            with self.subTest(mask=mask):
                self.compare(weights, {}, doubles, unit_game(weights, {}, doubles))

    def test_seeded_weighted_games_with_shared_loss_labels(self):
        rng = Random(77411)
        for case in range(60):
            weights = {e: rng.randint(1, 2) for e in rng.sample(range(1, 32), rng.randint(2, 5))}
            singles = {e: rng.randint(1, 7) for e in weights if rng.randrange(2)}
            doubles = {pair: rng.choice((8, 16, 24))
                       for pair in combinations(sorted(weights), 2) if rng.randrange(2)}
            with self.subTest(case=case, weights=weights, singles=singles, doubles=doubles):
                self.compare(weights, singles, doubles, unit_game(weights, singles, doubles))

    def test_every_partial_order_against_independent_continuations(self):
        weights = {8: 2, 3: 1, 29: 2, 101: 1}
        singles = {8: 3, 3: 2}
        doubles = {(3, 8): 4, (3, 29): 8, (8, 101): 4, (29, 101): 8}
        game = unit_game(weights, singles, doubles)
        for k in range(len(weights) + 1):
            for order in permutations(weights, k):
                with self.subTest(order=order):
                    cost = constrained_depth(*game, order)
                    if cost is None:
                        with self.assertRaises(ValueError):
                            score(weights, singles, doubles, order)
                    else:
                        self.assertEqual(score(weights, singles, doubles, order), cost)

    def test_nested_single_losses_change_the_best_order(self):
        # Once 81 has failed, a failure of 4 cannot add another lost trip.
        weights = {4: 1, 81: 1, 82: 1, 83: 1, 500: 7}
        a = {4: 1 << 3659, 81: (1 << 3659) | 4}
        b = {(81, 82): 1, (81, 83): 2}
        self.assertEqual(score(weights, a, b, [81, 4]), 3)
        self.assertEqual(score(weights, a, b, [4, 81]), 4)
        lower, order = solve(weights, a, b)
        self.assertEqual((lower, score(weights, a, b, order)), (3, 3))
        with self.assertRaises(ValueError):
            score(weights, a, b, [81])

    def test_last_vertex_bound_can_be_strict(self):
        # On a star the cover has size one and the independent leaves have size
        # four. Testing the hub first may still require testing every leaf.
        weights = dict.fromkeys(range(5), 1)
        doubles = {(0, i): 1 for i in range(1, 5)}
        game = unit_game(weights, {}, doubles)
        self.assertEqual(decision_depth(*game[:2]), 5)
        self.compare(weights, {}, doubles, game)

    def test_disconnected_components_must_share_the_failure_budget(self):
        # A star alone costs four and the isolated pair costs two. Whichever
        # group has the first failure determines which followups still matter.
        weights = dict.fromkeys(range(6), 1)
        doubles = {(0, 1): 1, (0, 2): 1, (0, 3): 1, (4, 5): 2}
        self.assertEqual(score(weights, {}, doubles, [0, 4]), 4)
        self.assertEqual(score(weights, {}, doubles, [4, 0]), 5)
        self.compare(weights, {}, doubles, unit_game(weights, {}, doubles))

    def test_invalid_weights_and_cut_descriptions(self):
        for w in (False, True, 0, -1, 1.0, None):
            with self.subTest(weight=w), self.assertRaises(ValueError):
                solve({0: w}, {0: 1}, {})
        for a, b in [({2: 1}, {}), ({0: 0}, {}), ({1: -1}, {}), ({1: True}, {}),
                     ({}, {(1, 0): 1}), ({}, {(0, 0): 1}), ({}, {(0, 2): 1}),
                     ({}, {(0, 1): 0}), ({}, {(0, 1): -1}), ({1: 2}, {(0, 1): 3})]:
            with self.subTest(single=a, double=b), self.assertRaises(ValueError):
                solve({0: 1, 1: 1}, a, b)
