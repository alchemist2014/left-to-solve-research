"""Check that the formal instance, published tables and physical graphs agree."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
LOWER = ROOT / "checks" / "lower"
PROOF = ROOT / "formal" / "Three.lean"


class LowerTests(unittest.TestCase):
    def test_entry_points_refuse_stripped_assertions(self):
        for name in sorted(LOWER.glob('verify_*.py')):
            with self.subTest(script=name.name):
                result = subprocess.run(
                    [sys.executable, "-B", "-O", str(name)], cwd=LOWER,
                    capture_output=True, text=True, timeout=10, check=False,
                )
                self.assertNotEqual(0, result.returncode)
                self.assertIn("assert", result.stderr.lower())

    def test_both_import_styles_replay(self):
        for suffix in ("binary", "physical", "frontier", "pair", "address"):
            name = "verify_" + suffix
            saved = (LOWER / (name+".json")).read_text()
            for args in (["-m","checks.lower."+name],[str(LOWER / (name+".py"))]):
                with self.subTest(args=args):
                    run = subprocess.run([sys.executable,"-B",*args],cwd=ROOT,
                                         capture_output=True,text=True,timeout=30,check=False)
                    self.assertEqual(0,run.returncode,run.stderr)
                    self.assertEqual(json.loads(saved), json.loads(run.stdout))

    def test_decoded_certificate_is_the_reported_table(self):
        text = PROOF.read_text()
        encoded = int(re.search(r"def data : ℕ := 0x([a-fA-F0-9]+)", text)[1], 16)
        table = json.loads((LOWER / "verify_frontier.json").read_text())["certificate"]
        self.assertEqual(59,len(table))
        fields = set()
        for name, row in table.items():
            key = sum(1 << int("1"+node,2) for node in name.split())
            index = key % 357
            self.assertNotIn(index, fields)
            fields.add(index)
            field = (encoded >> (80 * index)) % (1 << 80)
            self.assertEqual(key,field % (1<<16))
            self.assertEqual(row["mass"], (field>>16) % (1<<20))
            self.assertEqual(min(row["costs"].values()),field >> 36)

    def test_two_closures_physical_and_reduced(self):
        from checks.lower.verify_pair import certificate, network
        proof = (ROOT / "formal" / "Two.lean").read_text()
        result = certificate()
        self.assertEqual(result["free"]["travel"],203468400000)
        self.assertEqual(result["unit"]["optimum"],67814828820)
        self.assertGreater(result["unit"]["travel"],result["free"]["travel"])
        self.assertIn("2034684 ≤ C",proof)
        self.assertIn("informed = 67814828820",proof)
        _, _, edges, worlds = network(1)
        codes = {e: i for i,e in enumerate("ABCDEUXY", start=1)}
        self.assertEqual(len(edges),13)
        self.assertEqual([edges[x][2]//100000 for x in "abcde"],[55,56,72,55,55])
        coded = {frozenset(codes[v] for v in k):w for k,w in worlds.items()}
        rows = re.findall(r"\(mask (\d+) (\d+), (\d+)\)", proof)
        self.assertEqual(len(rows),6)
        self.assertEqual(coded, {frozenset((int(a),int(b))):int(w) for a,b,w in rows})

    def test_certificate_bytes_match_lean_receipts(self):
        for name in ("Two","Three"):
            path = PROOF.with_name(name + ".lean")
            result = json.loads(path.with_suffix(".json").read_text())
            self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(),result["sha256"])
            self.assertIn(name + ".obstruction", result["dependencies"])

    def test_composition_pays_for_pairs_of_added_options(self):
        from fractions import Fraction as Q
        from checks.lower.verify_compose import test_tree
        saved = json.loads((LOWER / "verify_compose.json").read_text())
        instance = next(t for t in saved['trees'] if t['seed']==2 and t['levels']==[2])
        self.assertEqual(test_tree(2,[2]), instance)
        # Two regular groups. At rank three the best arm-only sum follows
        # from the two increments in the uniform-family formula.
        lam, r, q = Q(64,59), Q(31,30), 2
        z = 0
        for n in (1, 2):
            z += min(n + 2*n*(lam+n-1) + lam*r + 2*r*(n-1) + (n-1)**2,
                     (r+(r+1)*(n-1))*(lam+n-1) + 2*r*n + n**2)
        p = (lam*r+2)/(lam+2)
        # Lower bound after subtracting the first winning-slot price.
        prefix = z/(2*(lam+2)) - r
        expected = prefix + p*Q(q*q+4*q+4,q+2)
        self.assertEqual(Q(instance["lower"]),expected)
        self.assertGreaterEqual(Q(instance["exact"]),expected)

    def test_the_sixteen_worlds_are_the_same(self):
        from checks.lower.verify_binary import graph
        costs = [1000000,1022540,1061479,1146455]
        weights = [77819,79688,82603,287,9922,76886,81613]
        s,t,edges,worlds = graph(costs,weights)
        self.assertEqual(len(edges),22)
        self.assertEqual(len(worlds),16)
        coded = {frozenset(int("1"+v,2) for v in k):w for k,w in worlds.items()}
        text = PROOF.read_text()
        rows = re.findall(r"\(mask (\d+) (\d+) (\d+), (\d+)\)", text)
        lean = {frozenset(map(int,(a,b,c))):int(w) for a,b,c,w in rows}
        self.assertEqual(16,len(rows))
        self.assertEqual(coded,lean)
        prices = text.split("def price (",1)[1].split("def top",1)[0]
        self.assertEqual(costs, list(map(int,re.findall(r"=> (\d+)",prices))))
        self.assertEqual(sum(w * (min(d for a,b,d in edges.values()
            if a==s and not any(b.startswith(f) for f in k))+3)
            for k,w in worlds.items()),1000002467756)
