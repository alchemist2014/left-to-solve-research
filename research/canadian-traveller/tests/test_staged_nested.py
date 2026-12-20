"""Small exact checks of the nesting obstruction and certificate framing."""

import copy
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product

from experiments.staged_audit.nested import (
    H,
    check_schedule,
    caps,
    inspect,
    frontier_limits,
    witness,
    manifest,
    score,
)


class NestedTest(unittest.TestCase):
    def setUp(self):
        self.leaf = dict(
            weights=[[0, 10], [3, 0]],
            hold=[1],
            terms=[[0, 1, 2, 60, 0, [[1, 0, 11]]], [3, 1, 2, 33, 0, [[1, 0, 6]]]],
        )
        self.data = dict(limits=[0] * 26, root=self.leaf)

    def inspect(self):
        return inspect(self.data, {1, 2}, [[100], [200]], 2)

    def test_strict_rounding(self):
        self.assertEqual(caps(197, 188)[:4], [196, 163, 138, 117])
        self.assertEqual(caps(197, 188)[25], 0)
        self.assertEqual(caps(1, 1)[:25], [h - 1 for h in H[:25]])

    def test_coupled_cost(self):
        text, info = self.inspect()
        self.assertEqual(info["leaves"][0]["margin"], 68)
        self.assertEqual(text.count("C 1 2 "), 2)
        self.data["limits"][0] = 7
        with self.assertRaises(ValueError):
            self.inspect()

    def test_cases_do_not_cross_allowances(self):
        self.data["root"] = {"split": [3, 1, 2, 1, 0], "1": self.leaf, "0": self.leaf}
        text, info = self.inspect()
        self.assertEqual(len(info["leaves"]), 2)
        self.assertEqual(text.count("C 1 2 60 0 0 0 "), 2)
        self.assertIn("C 1 2 33 0 0 1 1 1 2 ", text)

    def test_bad_quotes(self):
        for field, bad in [
            ("terms", self.leaf["terms"] * 2),
            ("hold", []),
            ("weights", [[0, 0], [3, 0]]),
            ("weights", [[3, 10], [3, 0]]),
        ]:
            item = copy.deepcopy(self.leaf)
            item[field] = bad
            self.data["root"] = item
            with self.assertRaises(ValueError):
                self.inspect()

    def test_weighted_prefix(self):
        self.leaf["weights"] = [[3, 20], [0, 5]]
        self.data["limits"][0] = 4
        self.data["limits"][3] = 2
        _, info = self.inspect()
        record = info["leaves"][0]
        self.assertEqual(record["excess"], 6)
        self.assertEqual(record["revenue"], 75)
        self.assertEqual(record["cap"], 60)
        self.assertEqual(record["margin"], 9)
        self.data["limits"][0] = 6
        with self.assertRaises(ValueError):
            self.inspect()

    def test_default_prefix(self):
        self.leaf["weights"] = [[0, 2], [3, 20]]
        self.leaf["terms"][0][4] = 3
        with self.assertRaises(ValueError):
            self.inspect()
        self.leaf["terms"][0][4] = 2
        self.inspect()

    def test_every_three_stage_prefix(self):
        for weights in product(range(3), repeat=3):
            if not sum(weights):
                continue
            self.leaf["weights"] = [[b, weights[b]] for b in (2, 0, 1)]
            for prices in product(range(4), repeat=3):
                self.leaf["terms"] = [
                    [b, 1, 2, 100, 0, [[1, 0, p]] if p else []]
                    for b, p in enumerate(prices)
                ]
                _, data = self.inspect()
                actual = data["leaves"][0]["excess"]
                all_prefixes = [sum(prices[:n]) - sum(weights[:n]) for n in range(4)]
                self.assertEqual(actual, max(all_prefixes))

    def test_malformed_branches(self):
        for split in (
            [25, 1, 2, 1, 0],
            [0, 1, 1, 1, 0],
            [0, 1, 2, 1, 1],
            [False, 1, 2, 1, 0],
        ):
            self.data["root"] = {"split": split, "0": self.leaf, "1": self.leaf}
            with self.assertRaises(ValueError):
                self.inspect()
        self.data["root"] = {"split": [0, 1, 2, 1, 0], "0": self.leaf}
        with self.assertRaises(ValueError):
            self.inspect()

    def test_frontier_limits(self):
        additive = H.copy()
        additive[0] += 3
        additive[13] += 1
        ratio = H.copy()
        ratio[0] += 9
        targets = frontier_limits(ratio, additive)
        self.assertEqual(targets["additive"], [h + 2 for h in H[:-1]] + [0])
        self.assertEqual(
            targets["frontier"][:10], [196, 165, 139, 118, 97, 80, 67, 56, 44, 37]
        )
        self.assertEqual(targets["frontier"][25], 0)
        for h, limit in zip(H[:25], targets["frontier"]):
            for n in range(h, h + 12):
                self.assertEqual(
                    n <= limit, (h != 188 or n - h < 9) and 17 * n < 18 * h
                )
        ratio[1] += 8
        with self.assertRaises(ValueError):
            frontier_limits(ratio, additive)

    def test_budget_zero_wire(self):
        base = [[1, 2, 1, [4]]]
        case = [1, 2, 3, 5, [], [7, 8]]
        plan = dict(span=25000, budget=0, plan=[[8, 2, 1]], cases=[case])
        self.assertIn("0 1 2 3 5 0 2 7 8", witness(base, {0: plan}))
        case[4] = [[1, 0, 1]]
        with self.assertRaises(ValueError):
            witness(base, {0: plan})
        plan["cases"] = []
        with self.assertRaises(ValueError):
            witness(base, {0: plan})

    def test_origin_support(self):
        self.data["limits"][0] = 1
        first = dict(weights=[[0, 10]], hold=[1], terms=[[0, 1, 2, 9, 8, [[1, 0, 9]]]])
        last = dict(
            weights=[[3, 1]],
            hold=[0, 1],
            free=3,
            terms=[[3, 1, 2, 1, 1000, [[0, 0, 1000]]]],
        )
        self.data["root"] = {"support": first, "next": last}
        request, result = self.inspect()
        self.assertIn("C 1 2 1 1000 3 ", request)
        self.assertEqual(result["leaves"][0]["eligible"], 1)
        self.assertEqual(result["leaves"][0]["threshold"], 9)
        self.assertEqual(result["leaves"][1]["margin"], 1)
        first["terms"][0][4] = 9
        with self.assertRaises(ValueError):
            self.inspect()
        first["terms"][0][4] = 8
        last["hold"] = [0]
        with self.assertRaises(ValueError):
            self.inspect()
        last["hold"] = [0, 1]
        last["terms"][0][5][0][0] = 1
        with self.assertRaises(ValueError):
            self.inspect()

    def test_private_grants(self):
        self.leaf["free"] = 1
        with self.assertRaises(ValueError):
            self.inspect()
        self.leaf["terms"].pop(0)
        self.leaf["free"] = 2
        _, data = self.inspect()
        self.assertEqual(data["leaves"][0]["revenue"], 27)
        for bad in (4, -1, False):
            self.leaf["free"] = bad
            with self.assertRaises(ValueError):
                self.inspect()

    def test_support_all_small_purchases(self):
        """Every affordable purchase paying the quote survives the support bound."""
        second = dict(weights=[[0, 1]], hold=[0, 1], terms=[[0, 1, 2, 20, 0, []]])
        for weight in range(1, 5):
            for prices in product(range(6), repeat=2):
                rates = [[e, 0, w] for e, w in enumerate(prices) if w]
                excess = sum(max(0, w - weight) for w in prices)
                for cap in (1, 2):
                    self.data["limits"][0] = cap
                    for slack in range(weight):
                        quote = cap * weight + excess - slack
                        first = dict(
                            weights=[[0, weight]],
                            hold=[0, 1],
                            terms=[[0, 1, 2, quote, 0, rates]],
                        )
                        self.data["root"] = {"support": first, "next": second}
                        _, result = self.inspect()
                        bound = result["leaves"][0]
                        keep = [w >= bound["threshold"] for w in prices]
                        self.assertEqual(bound["eligible"], sum(keep))
                        self.assertEqual(bound["threshold"], weight - slack)
                        for purchase in product((0, 1), repeat=2):
                            paid = sum(q * w for q, w in zip(purchase, prices))
                            if sum(purchase) <= cap and paid >= quote:
                                self.assertTrue(
                                    all(
                                        not q or keep[i] for i, q in enumerate(purchase)
                                    )
                                )

    def test_support_cannot_be_inferred_from_later_stages(self):
        self.data["limits"][3] = 5
        first = dict(weights=[[3, 10]], hold=[1], terms=[[3, 1, 2, 42, 0, []]])
        self.data["root"] = {"support": first, "next": self.leaf}
        with self.assertRaises(ValueError):
            self.inspect()

    def test_manifest_is_complete(self):
        with TemporaryDirectory() as temp:
            folder = Path(temp)
            for name in ("additive", "ratio"):
                (folder / name).mkdir()
                for b in range(25):
                    (folder / name / f"upper{b}.json.gz").touch()
            (folder / "additive.proof.gz").touch()
            with self.assertRaises(ValueError):
                manifest(folder)
            (folder / "frontier.proof.gz").touch()
            self.assertEqual(len(manifest(folder)), 52)
            (folder / "ratio" / "upper25.json.gz").touch()
            with self.assertRaises(ValueError):
                manifest(folder)

    def test_valid_frontier_inputs(self):
        self.assertEqual(score(H), (0, 1))
        for counts in [
            H[:-1],
            H[:-1] + [1],
            H[:3] + [133] + H[4:],
            [True] + H[1:],
            [187] + H[1:],
            H[:-2] + [1.0, 0],
        ]:
            with self.assertRaises(ValueError):
                score(counts)
        schedules = {b: {"plan": []} for b in range(25)}
        schedules[False] = schedules.pop(0)
        with self.assertRaises(ValueError):
            check_schedule(schedules)

    def test_distinct_ordered_purchases(self):
        plans = {b: {"plan": []} for b in range(25)}
        a, z = [7, 0, 3], [2, 4, 1]
        plans[0]["plan"] = [a, z]
        for swapped in ([z, a], [a, a], [z], [a, [2, 4, 2]]):
            plans[1]["plan"] = swapped
            with self.assertRaises(ValueError):
                check_schedule(plans)

    def test_prefix(self):
        plans = {b: {"plan": [[0, 0, 1]]} for b in range(25)}
        plans[0]["plan"].append([1, 0, 1])
        self.assertEqual(check_schedule(plans)[0], 2)
        plans[1]["plan"] = [[1, 0, 1]]
        with self.assertRaises(ValueError):
            check_schedule(plans)


if __name__ == "__main__":
    unittest.main()
