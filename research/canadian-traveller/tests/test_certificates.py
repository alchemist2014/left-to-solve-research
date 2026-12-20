"""End-to-end checks of auditable certificates and aggregate accounting."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from ctp.certified import MODES
from experiments.certificates import audit, python_run, summarize, check_bound
from experiments.advance_replay import hazards
from experiments.raw import link_archive
from tests.test_guarantee import world


class Audits(unittest.TestCase):
    def setUp(self):
        d = TemporaryDirectory()
        self.addCleanup(d.cleanup)
        path = Path(d.name)/"graph.txt"
        path.write_text("5 6\n0 2 1 1 1\n0 1 500000 1 0\n2 1 8 1 0\n"
                        "2 3 1 1 0\n3 1 1 1 0\n3 4 1 0 1\n")
        self.g = link_archive(path)
        self.net = world([(0,2,1,"both"),(0,1,500000),(2,1,8),(2,3,1),(3,1,1),(4,3,1)])

    def replay(self,wire,closed=frozenset(),mode="safe"):
        return audit(self.g,0,1,closed,hazards(self.g,closed),wire,mode)[0]

    def test_step_index_and_visited_vertex(self):
        row = self.replay((3,[0,3,4],[(0,3),(1,4)]))
        self.assertEqual((row["end"],row["cost"],row["stops"],row["queries"]),(1,3,2,2))
        for q in ([(0,0)],[(1,0)],[(2,5)],[(3,1)],[(0,3),(1,3)],
                  [(0,4),(0,4)],[(1,4),(0,5)],[(-1,3)],[(1,8)]):
            with self.subTest(q=q), self.assertRaises(ValueError):
                self.replay((3,[0,3,4],q))
        with self.assertRaises(ValueError):
            self.replay((3,[0,3,4],[(0,3)]),mode="local")

    def test_revisiting_query(self):
        # The two observations at 0 happen on different visits.
        row = self.replay((500002,[0,0,1],[(0,3),(2,4)]))
        self.assertEqual((row["query_visits"],row["stops"]),(2,1))

    def test_cost_and_status(self):
        for wire in ((3,[0,2],[]),(500001,[1],[]),(None,[0],[]),(2,[0,3],[]),
                     (3,[0,-1,4],[]),(3,[0,3,4],[])):
            with self.assertRaises(ValueError):
                self.replay(wire,{4})

    def test_certificate_boundaries(self):
        for mode in MODES:
            check_bound(mode,4,4)
        for mode,c in (("quarter",6),("whole",5),("optimal",7),("double",9),("local",3)):
            with self.assertRaises(ValueError):
                check_bound(mode,4,c)
        check_bound("quarter",4,5)
        check_bound("double",4,8)
        check_bound("safe",4,40000)
        with self.assertRaises(ValueError):
            check_bound("safe",4,None)

    def test_summary_validates_all_rows(self):
        row = dict(case="pool50",s=0,t=1,opt=3,baseline=3)
        for mode in MODES:
            row[mode] = python_run(self.net,0,1,set(),mode,None)
        res = summarize([row])["pool50"]["arms"]
        self.assertEqual(res["whole"]["queries_mean"],2)
        self.assertEqual(res["local"]["queries"],0)
        self.assertEqual(res["optimal"]["mean"],1)
        for mode,key,bad in (("whole","cost",4),("local","hits",1),("optimal","queries",-1),
                             ("cautious","stops",-1),("double","cost",None)):
            r = deepcopy(row)
            r[mode][key] = bad
            with self.assertRaises(ValueError):
                summarize([r])
