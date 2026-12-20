import unittest

from experiments.summarize import describe, nearest, pair


def example():
    row = dict(s="10",t="22",case="pool50",opt="100",clear="50",
               blocks="79",hit="1",switch="0",directed="110")
    for name in ("guarded","restart","bridge","replan"):
        row[name] = "110"
        row[name+"_observed"] = "1"
        row[name+"_reverse"] = "0"
    row["bridge"] = " ".join(["100"]*15+["260"])
    row["bridge_reverse"] = "1"
    return row


class TestSummary(unittest.TestCase):
    def test_mean_within_pairs(self):
        rows = [example(),example()]
        rows[1]["s"] = "11"
        rows[1]["bridge"] = " ".join(["120"]*16)
        desc = describe([pair(r) for r in rows])
        self.assertEqual(desc["n"], 2)
        self.assertAlmostEqual(desc["bridge"]["mean"],1.15)
        self.assertAlmostEqual(desc["bridge"]["median"],1.1)
        self.assertAlmostEqual(desc["bridge"]["max"],1.2)
        self.assertAlmostEqual(desc["bridge"]["max_single"],2.6)
        self.assertEqual(desc["guarded_vs_bridge"]["wins"],1)
        self.assertEqual(desc["guarded_vs_bridge"]["ties"],1)
        self.assertAlmostEqual(desc["bridge"]["reverse_rate"],1/16)

    def test_ranks(self):
        self.assertEqual(nearest(list(range(1,21)),95),19)
        self.assertEqual(nearest([1,3,5,9],50),3)
        self.assertEqual(describe([]),{"n":0})

    def test_reject_bad(self):
        for key,value in (("replan","99"),("bridge","110"),("guarded_reverse","2")):
            with self.assertRaises(ValueError):
                pair(dict(example(),**{key:value}))


if __name__ == "__main__":
    unittest.main()
