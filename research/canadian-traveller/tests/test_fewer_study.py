"""The pilot split and archived controls are part of the experiment."""
from copy import deepcopy
import unittest

from ctp.certified import PRICES
from experiments.fewer import pilot_nodes, validate_runs, wide_run, PILOT, LIMIT
from experiments.directed import pairs_ok
from tests.test_guarantee import world


class FollowUp(unittest.TestCase):
    def test_order_and_duplicate(self):
        points = [dict(lon=str(i-31),lat="1",city="a",node=str(2*i)) for i in range(61)]
        self.assertEqual(pilot_nodes(reversed(points+[points[7]])),tuple(range(6,122,12)))
        self.assertEqual(len(set(PILOT)),10)
        self.assertEqual(LIMIT,65536)

    def test_wide_search_and_fallback(self):
        # The alternate way back requires discovering many more than 128 vertices.
        net = world([(0,2,1),(0,1,180000,"both"),(2,1,1000),(2,3,700),(3,0,1)]+
                    [(2,i,1) for i in range(4,155)])
        for name in PRICES:
            x = wide_run(net,0,1,{2},name,None)
            self.assertEqual((x["cost"],x["queries"],x["hits"],x["moves"]),
                             (180702,1,0,4))
        with self.assertRaises(ValueError):
            wide_run(net,0,1,{2},"local",None)

    def test_replay_verifies_archived_candidate_against_separate_controls(self):
        from experiments.fewer import join_controls
        unchanged = [dict(case="storm",s=i,t=1-i,opt=10,baseline=10) for i in (0,1)]
        arms = {p:dict(cost=10,walked=10,queries=0,hits=0,stops=0,query_visits=0,found=0)
                for p in PRICES}
        candidate = []
        for r in unchanged:
            candidate.append({**r,**{p:dict(a,end=r["t"]) for p,a in arms.items()}})
        lookup = join_controls(reversed(candidate),unchanged,[0,1],["storm"])
        self.assertEqual(lookup[("storm",0,1)],candidate[0])
        for bad in (dict(opt=9),dict(baseline=91)):
            changed = [{**candidate[0],**bad},candidate[1]]
            with self.assertRaisesRegex(ValueError,"prior record"):
                join_controls(changed,unchanged,[0,1],["storm"])
        for bad in (candidate[:1],candidate+[candidate[1]]):
            with self.assertRaises(ValueError):
                join_controls(bad,unchanged,[0,1],["storm"])

    def test_validate_and_pair(self):
        arms = {p:dict(cost=12,walked=12,queries=0,hits=0,stops=0,
                       query_visits=0,found=0,end=1) for p in PRICES}
        row = dict(case="pool50",s=0,t=1,opt=10,baseline=10,**arms)
        previous = dict(case="pool50",s=0,t=1,opt=10,baseline=10)
        validate_runs(row,previous,1)
        for name,bad in (("cost",9),("cost",None),("walked",15),("queries",-1),
                         ("hits",1),("end",0),("stops",1),("query_visits",1)):
            data = deepcopy(row)
            data["scale16"][name] = bad
            with self.subTest(name=name),self.assertRaises(ValueError):
                validate_runs(data,previous,1)
        for name in ("opt","baseline","case","s","t"):
            with self.subTest(name=name),self.assertRaises(ValueError):
                validate_runs(row,{**previous,name:99},1)
        for case in ("clear",):
            clean = dict(row,case=case)
            with self.assertRaises(ValueError):
                validate_runs(clean,dict(previous,case=case),1)
            clean["plain"].update(cost=10,walked=10)
            validate_runs(clean,dict(previous,case=case),1)
        with self.assertRaises(ValueError):
            pairs_ok([row,row],[0,1],["pool50"])
