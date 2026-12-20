"""Check the saved atlas against the frozen inputs, without a road index."""
import csv
from copy import deepcopy
from fractions import Fraction
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import unittest

from atlas import verify
from atlas.derive import packed
from experiments.shared_audit.verify import INDEX_SHA


ROOT = Path(__file__).resolve().parents[1]
STAGED = ROOT / "experiments" / "results" / "staged"
VIEWER = Path(os.environ.get("ATLAS_HTML", ROOT / "Puerto Rico road study.html"))


def archive(name):
    path = STAGED / name
    opener = gzip.open if name.endswith(".gz") else open
    with opener(path, "rb") as stream:
        return json.load(stream)


class AtlasArchives(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if "ATLAS_HTML" not in os.environ and not VIEWER.is_file():
            raise unittest.SkipTest("Build the local atlas or set ATLAS_HTML")
        page = VIEWER.read_bytes()
        marker = b'<script id="dataset" type="application/json">'
        if page.count(marker) != 1:
            raise ValueError("Expected one embedded atlas")
        cls.blob = page.split(marker, 1)[1].split(b"</script>", 1)[0]
        cls.core = json.loads(cls.blob)
        if "study" not in cls.core:
            raise ValueError("Missing comparison data in the built atlas")
        cls.study = cls.core.pop("study")
        cls.pairs = [(s, t) for s, t, *_ in cls.core["base"]]
        cls.original = cls.core["plans"]["250m"]

    def triples(self, ids):
        return [self.study["intervals"][i][:3] for i in ids]

    def test_verify_assembled_study(self):
        self.assertEqual(self.study["version"], 1)
        self.assertEqual(self.study["index"], INDEX_SHA)
        core = packed(self.core).encode()
        self.assertEqual(sha256(core).hexdigest(), verify.PIN)
        self.assertEqual(verify.checked_bytes(core), self.core)
        self.assertTrue(self.blob.startswith(core[:-1] + b',"study":'))
        verify.verify_study(self.core, self.study)
        self.assertEqual(verify.checked_bytes(self.blob)["study"], self.study)
        self.assertRaises(ValueError, verify.checked_bytes, self.blob + b" ")

    def test_intervals_and_geography(self):
        widths = archive("batches/widths.json.gz")
        self.assertEqual((len(widths), sum(map(len, widths))), (94_259, 572_680))
        extra = self.study["extraGeo"]
        core = self.core["geo"]
        items = self.study["intervals"]
        self.assertEqual(len(items), 354)
        self.assertEqual(len({tuple(row[:3]) for row in items}), len(items))
        required = {str(row[0]) for row in items}
        self.assertEqual(len(required), 223)
        self.assertEqual(set(extra), required - core.keys())
        self.assertEqual(len(extra), 14)
        lines = core | extra
        for edge, first, size, cm in items:
            self.assertEqual(len(lines[str(edge)]), 2 * (len(widths[edge]) + 1))
            self.assertGreaterEqual(first, 0)
            self.assertGreater(size, 0)
            self.assertLessEqual(first + size, len(widths[edge]))
            self.assertEqual(cm, sum(widths[edge][first:first + size]))
            self.assertTrue(size == 1 or cm <= 25_000)

    def test_extract_with_archived_segment_lengths(self):
        from atlas.expand import extract
        # Extraction uses lengths only. The road index and map file are unnecessary.
        roads = [(0, 1, [(j, cm, 3) for j, cm in enumerate(chain)])
                 for chain in archive("upgrades/widths.json.gz")]
        extracted, needed = extract(STAGED, self.core, roads)
        self.assertEqual(set(needed), {r[0] for r in self.study["intervals"]})
        self.assertEqual(extracted, {k: v for k, v in self.study.items() if k != "extraGeo"})
        roads[0][2][0] = (0, roads[0][2][0][1] + 1, 3)
        self.assertRaises(ValueError, extract, STAGED, self.core, roads)

    def test_all_independent_and_nested_witnesses(self):
        order = self.study["order"]
        bounds = archive("common.json")["bounds"]
        independent = order["independent"]
        self.assertEqual([[len(r), len(r)] for r in independent], bounds)
        self.assertEqual(self.triples(independent[0]), [r[:3] for r in self.original["reports"]])
        for b in range(1, 25):
            witness = archive(f"common/upper{b}.json.gz")
            self.assertEqual(self.triples(independent[b]), witness["plan"])
        spans = self.triples(independent[5])
        self.assertIn([5278, 7, 13], spans)
        self.assertIn([5278, 15, 8], spans)
        positions = [(e, x) for e, start, n in spans for x in range(start, start + n)]
        self.assertEqual((len(spans), len(set(positions)), len(positions)), (76, 250, 264))
        for label, worst, factor in (("additive", 3, [18, 17]), ("ratio", 9, [197, 188])):
            policy = order[label]
            counts = policy["counts"]
            self.assertEqual((policy["maximum_extra"], policy["factor"]), (worst, factor))
            self.assertEqual(counts, archive("nested.json")[label]["counts"])
            self.assertEqual(len(policy["full"]), counts[0])
            self.assertEqual(counts[14:], list(map(len, independent[14:])))
            for b, count in enumerate(counts[:-1]):
                expected = archive(f"nested/{label}/upper{b}.json.gz")["plan"]
                self.assertEqual(self.triples(policy["full"][:count]), expected)

    def test_every_purchase_and_directed_saving(self):
        calls = archive("upgrades.json")
        singles = calls["rules"]["250m"]["steps"]
        batches = archive("batches.json")["steps"]
        start = [r[0] for r in self.original["trips"]]
        self.assertEqual(sum(start), 29_925_203_063)
        final = {}
        for rule, steps in (("singles", singles), ("pairs", batches)):
            stages = self.study["upgrade"][rule]
            costs = start.copy()
            prefix = []
            for row, step in zip(stages, [None, *steps], strict=True):
                added = []
                if step:
                    added = step["offers"] if rule == "pairs" else [step["winner"]]
                self.assertEqual(self.triples(row["added"]), added)
                prefix.extend(added)
                k = len(prefix)
                self.assertEqual(row["k"], k)
                if rule == "pairs":
                    source = f"batches/purchases-{k:02d}.json.gz"
                else:
                    call, = [key for key, rec in calls["calls"].items()
                             if key.startswith("250m-") and rec["extras"] == sorted(prefix)]
                    source = f"upgrades/{call}.json.gz"
                source_rows = archive(source)
                self.assertEqual(len(source_rows), len(self.pairs))
                expected = {(s, t): w for s, t, w, *_ in source_rows}
                self.assertEqual(expected.keys(), set(self.pairs))
                before = sum(costs)
                changed = set()
                for i, saving in row["changes"]:
                    self.assertNotIn(i, changed)
                    self.assertTrue(0 <= i < len(costs))
                    self.assertGreater(saving, 0)
                    costs[i] -= saving
                    self.assertGreaterEqual(costs[i], self.core["base"][i][2])
                    changed.add(i)
                self.assertEqual(costs, [expected[pair] for pair in self.pairs])
                self.assertEqual(row["stepHits"], len(changed))
                self.assertEqual(row["totalCm"], sum(costs))
                improved = sum(w < v for w, v in zip(costs, start, strict=True))
                self.assertEqual(row["improved"], improved)
                if step:
                    self.assertEqual((row["stepHits"], before - sum(costs)),
                                     (step["hits"], step["saved"]))
                if k in (2, 4, 25):
                    final[rule, k] = costs.copy()
        self.assertEqual(final["singles", 2], final["pairs", 2])
        for key, expected in ((("singles", 2), (165_904_384, 724)),
                              (("singles", 4), (275_179_465, 774)),
                              (("pairs", 4), (297_200_945, 1051)),
                              (("singles", 25), (580_836_671, 2059)),
                              (("pairs", 25), (914_696_481, 1793))):
            costs = final[key]
            improved = sum(w < v for w, v in zip(costs, start, strict=True))
            self.assertEqual((sum(start) - sum(costs), improved), expected)
        diff = [b - a for a, b in zip(final["singles", 25], final["pairs", 25], strict=True)]
        self.assertEqual((sum(d < 0 for d in diff), sum(d > 0 for d in diff), diff.count(0)),
                         (1164, 728, 1768))

    def test_each_detailed_budget_matches_its_witness(self):
        with gzip.open(STAGED / "250m.jsonl.gz", "rt") as stream:
            curves = [json.loads(line) for line in stream]
        detail = self.study["allocation"]["detail"]
        witnesses = {r["objective"]: r for r in archive("allocations.json.gz")["250m"]
                     if r["cap"] == 18_300}
        comparisons = archive("comparison.json.gz")["selected"]["shortest"]
        witnesses["limited"], = [r for r in comparisons if r["tolerance"] == 51_813]
        expected = {"total": (27_838_239_540, Fraction(2235, 1148), 0),
                    "worst": (27_846_896_665, Fraction(7068477, 5073035), 166),
                    "limited": (27_847_837_834, Fraction(7068477, 5073035), 412)}
        for label, (total, ratio, longer) in expected.items():
            choices = witnesses[label]["proof"]["choices"]
            by_pair = {(s, t): [q, dict(curve)[q]]
                       for (s, t, d, curve), q in zip(curves, choices, strict=True)}
            rows = detail[label]
            self.assertEqual(rows, [by_pair[p] for p in self.pairs])
            self.assertEqual(sum(q for q, w in rows), 18_300)
            self.assertEqual(sum(w for q, w in rows), total)
            self.assertEqual(max(Fraction(w, b[2]) for (_, w), b in
                                 zip(rows, self.core["base"], strict=True)), ratio)
            diff = [r[1] - ref[1] for r, ref in zip(rows, detail["total"], strict=True)]
            self.assertEqual(sum(d > 0 for d in diff), longer)
            if label != "total":
                self.assertEqual(sum(d < 0 for d in diff), 99)
            if label == "limited":
                self.assertEqual(max(diff), 51_813)
        for pair, checks, change in (((20949, 60114), (20, 5), 717_095),
                                     ((59869, 59870), (0, 15), -676_568)):
            i = self.pairs.index(pair)
            a, b = detail["total"][i], detail["worst"][i]
            self.assertEqual(((a[0], b[0]), b[1] - a[1]), (checks, change))

    def test_every_budget(self):
        from atlas.expand import decode_priority
        rows = decode_priority(self.study["allocation"]["priority"])
        self.assertEqual(len(rows), 61_920)
        with gzip.open(STAGED / "priority.csv.gz", "rt") as stream:
            reader = csv.reader(stream)
            next(reader)
            for actual, source in zip(rows, reader, strict=True):
                self.assertEqual(actual, list(map(int, source[:6])))
        self.assertEqual(sum(b[4] > a[4] for a, b in zip(rows, rows[1:])), 123)
        self.assertEqual(len({(n, d) for _, _, n, d, *_ in rows}), 3102)
        self.assertEqual(rows[639][4] - rows[638][4], 6_612_941)
        self.assertEqual(next(b for b, _, n, d, *_ in rows
                              if [n, d] == [7_068_477, 5_073_035]), 3285)
        self.assertEqual(next(row[0] for row in rows[1:] if row[5] == 0), 46_318)
        self.assertEqual(rows[46_327][5], 2)
        self.assertTrue(all(row[5] == 0 for row in rows[46_328:]))

    def test_semantic_mutations_without_byte_pin(self):
        # Each mutation starts from the same passing artifact. Call the semantic
        # validator directly so a blanket file digest cannot cover a missing check.
        verify.verify_study(self.core, self.study)
        extra = next(iter(self.study["extraGeo"]))
        order = self.study["order"]
        single = self.study["upgrade"]["singles"][1]
        mutations = [
            (("version",), True),
            (("extraGeo",), list(self.study["extraGeo"])),
            (("extraGeo", "9308", 0), 2**53-1),
            (("extraGeo", "9308"), self.study["extraGeo"]["9308"] + [0, 0]),
            (("intervals", 188, 3), 1),
            (("upgrade", "singles", 1, "k"), True),
            (("upgrade", "singles", 1, "totalCm"), float(single["totalCm"])),
            (("order", "additive", "counts", 5), 77),
            (("order", "independent", 0), 123),
            (("allocation", "priority", "minimum", -1), -12),
            (("allocation", "priority", "roof", 3, 0), 5),
            (("index",), "0" * 64),
            (("intervals", 0, 1), -1),
            (("intervals", 0, 2), 0),
            (("intervals", 0, 3), 0),
            (("intervals", 1), self.study["intervals"][0]),
            (("extraGeo", extra), [0, 0]),
            (("order", "independent", 5, 0), order["independent"][5][1]),
            (("order", "independent", 25), [0]),
            (("order", "additive", "counts", 13), 17),
            (("order", "ratio", "factor"), [197, 187]),
            (("order", "additive", "maximum_extra"), 4),
            (("order", "ratio", "full", 0), -1),
            (("upgrade", "singles", 1, "totalCm"), single["totalCm"] + 1),
            (("upgrade", "singles", 1, "changes", 0, 0), -1),
            (("upgrade", "singles", 1, "changes", 0, 1), 0),
            (("upgrade", "pairs", 1, "k"), 1),
            (("upgrade", "pairs", 2, "stepHits"), 1051),
            (("upgrade", "pairs", 2, "improved"), 331),
            (("allocation", "priority"), {}),
            (("allocation", "detail", "worst", 0, 0), 21),
            (("allocation", "detail", "total", 0, 1), self.core["base"][0][2] - 1),
            (("allocation", "detail", "limited"), self.study["allocation"]["detail"]["worst"]),
        ]
        altered = deepcopy(self.study)
        a, b = altered["allocation"]["detail"]["worst"][0:4:3]
        a[0], b[0] = b[0], a[0]
        self.assertRaises(ValueError, verify.verify_study, self.core, altered)
        altered = deepcopy(self.study)
        a, b = (p["added"] for p in altered["upgrade"]["pairs"][1:4:2])
        a[0], b[1] = b[1], a[0]
        self.assertRaises(ValueError, verify.verify_study, self.core, altered)
        for path, replacement in mutations:
            with self.subTest(path=path):
                changed = deepcopy(self.study)
                parent = changed
                for key in path[:-1]:
                    parent = parent[key]
                parent[path[-1]] = replacement
                self.assertRaises(ValueError, verify.verify_study, self.core, changed)
