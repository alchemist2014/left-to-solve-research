"""Check that search counts and limits are reported in the declared units."""
import unittest
from copy import deepcopy

from experiments.caps import ARMS
from experiments.caps_report import join, summarize


class CappedReport(unittest.TestCase):
    def rows(self):
        data = []
        for s in range(1,21):
            n = s%2
            row = dict(s=s,t=21,case="example",opt=100,baseline=100)
            item = dict(cost=100+s,walked=100+s,queries=s,hits=n,found=1,
                        query_visits=1,moves=2,stops=1,end=21,searches=1,
                        planned=n,cutoffs=int(s==17),plans=[8,3],digest="b"*64)
            for name in ARMS:
                row[name] = dict(item,plans=[1,1] if name=="basic" else [8,3])
            row["whole"] = dict(item,cost=100,walked=100,queries=10)
            row["double"] = dict(item,cost=100,walked=100,queries=9)
            data.append(row)
        return data

    def test_group(self):
        g = summarize(self.rows())
        self.assertEqual(g["pairs"],20)
        self.assertEqual(set(g["arms"]),set(ARMS)|{"whole","double"})
        a = g["arms"]["cap200"]
        self.assertAlmostEqual(a["mean"],1.105)
        self.assertEqual((a["p95"],a["max"]),(1.19,1.2))
        self.assertEqual((a["queries_mean"],a["queries_p95"],a["queries_max"]),(10.5,19,20))
        self.assertEqual((a["searches"],a["cutoffs"],a["planned"]),(20,1,10))
        self.assertEqual((a["changes"],a["replans"],a["plans"]), (20,20,{"3":20,"8":20}))
        self.assertEqual(a["first"],{"8":20})
        self.assertEqual(a["worst"]["s"],20)
        self.assertEqual(a["found"],20)
        self.assertEqual(a["local_closures"],10)
        self.assertEqual((a["more_checks"],a["fewer_checks"],a["same_checks"]),(10,9,1))
        self.assertEqual(g["paired"]["cap200-double"]["more"],11)

    def test_joint_coverage(self):
        rows = self.rows()[:2]
        rows[0]["t"],rows[1]["t"] = 2,1
        for r in rows:
            for name in ARMS:
                r[name]["end"] = r["t"]
        control = deepcopy(rows)
        for r in rows:
            del r["whole"],r["double"]
        source = dict(sites={1:1,2:2},cases={"example":{7}})
        join(rows,control,source)
        self.assertEqual(rows[1]["double"]["queries"],9)
        for wrong in ([rows[1]],rows+[rows[0]],[dict(rows[0],opt=95),rows[1]]):
            with self.assertRaises(ValueError):
                join(wrong,control,source)
