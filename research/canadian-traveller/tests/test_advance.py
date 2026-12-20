"""Validate arm pairing and the two-failure boundary."""
import unittest
from ctp.graph import Graph
from ctp.mandatory import Network
from experiments.advance import simulate, indicators, summarize, pairs_ok


class Advance(unittest.TestCase):
    def test_capture(self):
        net=Network(Graph(3, [(0,1,1),(1,2,1),(0,2,3)]), [(1,0)]*3)
        f={1}
        runs=[simulate(net,0,2,f,pen,check) for pen in (0,100000,None) for check in (0,1)]
        self.assertIsNone(runs[0]["cost"])
        self.assertEqual(runs[1]["cost"],3)
        self.assertEqual(runs[1]["queries"],1)
        self.assertEqual(runs[1]["hits"],1)
        self.assertEqual(runs[1]["stops"],1)
        self.assertTrue(all(x["queries"]==0 for x in runs[2:]))
        self.assertEqual(indicators([runs[0]],[3],[None])["stranded"],1)
        self.assertEqual(indicators([runs[1]],[3],[None])["rescued"],1)
        self.assertEqual(indicators([runs[0]],[3],[3])["newly_stranded"],1)

    def test_coverage(self):
        rows = [dict(case="a",s=i,t=j) for i,j in [(0,1),(1,0)]]
        pairs_ok(rows,[0,1],{"a"})
        with self.assertRaises(ValueError):
            pairs_ok(rows[:1]*2,[0,1],{"a"})
        with self.assertRaises(ValueError):
            pairs_ok(rows,[0,1],{"a","b"})

    def test_exposure_length(self):
        from experiments.advance import LENGTH, BASE
        net=Network(Graph(3,[(0,1,2),(1,2,4),(0,2,9)]),[(1,0)]*3)
        outcomes = {key:simulate(net,0,2,{1},penalty,advance)
                    for key,(penalty,advance) in LENGTH.items()}
        data = [dict(case="pool50", s=0, t=2, opt=9, **outcomes)]
        stats = summarize(data,LENGTH)["pool50"]["arms"]
        self.assertEqual(stats[BASE]["stranded"],1)
        self.assertEqual(stats["quarter"]["stranded"],1)
        self.assertEqual(stats["unit"]["stranded"],0)
        self.assertEqual(stats["four"]["rescued"],1)
        for key in LENGTH:
            for field in ("queries","hits","stops"):
                with self.subTest(arm=key,field=field):
                    outcomes[key][field] = 1
                    with self.assertRaisesRegex(ValueError,"remote"):
                        summarize(data,LENGTH)
                    outcomes[key][field] = 0
