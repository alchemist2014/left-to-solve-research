from io import StringIO
import unittest

from experiments.caps import ARMS
from experiments.cap_replay import play, check_inputs_and_pairs


class SimulatedMap:
    n = 3
    u = [0,0,2,2]
    v = [2,1,1,1]

    @staticmethod
    def step(x,e):
        if (x,e)==(0,0):
            return 2,1
        if (x,e)==(2,2):
            return 1,1
        raise ValueError("impossible step")


class Stub:
    def __init__(self,when=0):
        self.stdin = StringIO()
        self.stdout = StringIO(f"1 2 2 0 2 1 {when} 2 1 0 0 1 16\n")


class Audit(unittest.TestCase):
    def test_query_and_timing(self):
        proc = Stub()
        entry,seen,questions = play(proc,1,SimulatedMap(),0,1,3,frozenset(),{})
        self.assertEqual((entry["queries"],entry["plans"],entry["end"]),(1,[16],1))
        self.assertEqual(proc.stdin.getvalue(),"1 0 1 3 0\n")
        self.assertEqual(questions,{2})
        self.assertEqual(seen,{0,1,2})
        with self.assertRaises(ValueError):
            play(Stub(1),1,SimulatedMap(),0,1,3,frozenset(),{})
        with self.assertRaises(ValueError):
            play(Stub(),1,SimulatedMap(),0,1,3,frozenset([2]),{2:{2}})

    def test_reject_wrong_search_or_plan_counts(self):
        for counters in ("2 0 0 1 16","1 0 0 2 16 16"):
            proc = Stub()
            proc.stdout = StringIO("1 2 2 0 2 1 0 2 "+counters+"\n")
            with self.assertRaisesRegex(ValueError,"chronology"):
                play(proc,1,SimulatedMap(),0,1,3,frozenset(),{})

    def test_local_replan_and_paid_failure(self):
        # At vertex 2 a separate closed incident spur is observed for free.
        proc = Stub()
        with self.assertRaisesRegex(ValueError,"chronology"):
            play(proc,1,SimulatedMap(),0,1,3,frozenset({3}),{2:{3},1:{3}})
        proc.stdout = StringIO("1 2 2 0 2 1 0 2 1 0 0 2 16 16\n")
        play(proc,1,SimulatedMap(),0,1,3,frozenset({3}),{2:{3},1:{3}})
        # Two probes on the same visit. Failure, replan, then open.
        proc.stdout = StringIO("1 2 2 0 2 2 0 3 0 2 2 0 0 2 16 16\n")
        play(proc,1,SimulatedMap(),0,1,3,frozenset({3}),{2:{3},1:{3}})

    def test_accounting(self):
        rows = [dict(s=i,t=1-i,case="clear") for i in (0,1)]
        meta = dict(sites=[0,1],logical_runs=len(ARMS)*2)
        source = dict(sites={0:0,1:1},cases={"clear":[]})
        check_inputs_and_pairs(rows,meta,source)
        for data in ([],rows[:1],rows+rows):
            with self.assertRaises(ValueError):
                check_inputs_and_pairs(data,meta,source)
        with self.assertRaises(ValueError):
            check_inputs_and_pairs(rows,dict(meta,logical_runs=2),source)
