"""Structural checks must also reject consistent hashes of impossible data."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from ctp.fast_deadline import Problem, Source, Target
from experiments.advance import write_records
from experiments.deadline_roads import load as contract
from experiments.deadlines import analyze
from experiments import deadlines_report as module


class Archive(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name)
        raw = self.path/"roads"
        raw.write_text("4 3\n0 1 1 1 1\n1 2 5 1 1\n2 3 1 1 1\n")
        roads = contract(raw,{10:0,12:3})
        self.sites = roads.sites
        self.meta = dict(view="original",protocol="f"*64)
        self.receipt = dict(**self.meta,targets={},chains=roads.describe())
        self.args = (roads.net,roads,self.sites,self.meta)
        self.rows = {}
        for s,t in ((10,12),(12,10)):
            p = Problem(Target(roads.net,self.sites[t],self.sites.values(),roads=roads),
                        Source(roads.net,self.sites[s]))
            self.rows[t] = analyze(p,s,t)

    def call(self,rows):
        for t,row in rows.items():
            path = self.path/f"{t}.jsonl.gz"
            write_records(path,[row])
            self.receipt["targets"][str(t)] = dict(
                digest=sha256(path.read_bytes()).hexdigest(),
                labels=sum(row["labels"].values()),fallbacks=row["fallbacks"],states=2,cuts=1)
        (self.path/"manifest.json").write_text(json.dumps(self.receipt))
        with patch.object(module,"network",return_value=self.args), \
             patch.object(module,"folder",return_value=self.path), \
             patch.object(module,"sources",return_value=self.args[2:]):
            return module.load(True)[0]

    def test_three_segments(self):
        report = self.call(self.rows)
        self.assertEqual((report["base_macro_steps"],report["base_physical_steps"],
                          report["excluded"],report["feasible_worlds"]),(2,6,6,2))

    def test_impossible_metadata(self):
        for edit in ("path","digest","mandatory","length"):
            rows = deepcopy(self.rows)
            row = rows[10]
            if edit=="mandatory":
                row["mandatory"] = 4
            else:
                for arm in ("base","best"):
                    for outcome in row[arm].values():
                        outcome[edit] = dict(path=[1],digest="1"*64,length=6)[edit]
                if edit=="length":
                    row["opt"] = 6
            with self.subTest(edit=edit),self.assertRaises(ValueError):
                self.call(rows)
