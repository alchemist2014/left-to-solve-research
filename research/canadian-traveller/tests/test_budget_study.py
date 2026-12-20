"""Check the budget follow-up independently of the live road files."""
from copy import deepcopy
import unittest

from checks.deadline import graph
from ctp.fast_deadline import Source, Target, Problem
from experiments.budgets import analyze, validate
from experiments.budgets_report import nondominated, summarize


class BudgetStudy(unittest.TestCase):
    def setUp(self):
        net = graph(8,[(0,2,10,1),(2,1,10,1),
                       (0,3,6,1),(3,4,6,1),(4,1,7,1),
                       (0,5,1,1),(5,6,2,1),(6,7,3,1),(7,1,4,1)])
        self.p = Problem(Target(net,1,[0]),Source(net,0))
        self.row = analyze(self.p,15,19)

    def test_validate_path_and_front(self):
        row = self.row
        self.assertEqual([(i["checks"],i["length"]) for i in row["plans"]],
                         [(1,20),(2,19),(3,10)])
        validate(row,self.p)
        for edit in ("order","path","checks","length","opt","labels"):
            candidate = deepcopy(row)
            if edit=="order":
                candidate["plans"].reverse()
            elif edit in ("opt","labels"):
                candidate[edit] = False
            else:
                candidate["plans"][1][edit] = dict(path=[1],checks=2.0,length=20)[edit]
            with self.assertRaises(ValueError):
                validate(candidate,self.p)

    def test_budget_and_comparison(self):
        self.assertEqual(nondominated([(3,10),(4,10),(0,25),(2,19),(1,20),(1,21),(1,20),
                                       (10,15)]),[(0,25),(1,20),(2,19),(3,10)])
        extra = summarize([self.row],1,True)
        self.assertEqual((extra["shorter"],extra["mean_ratio"],extra["mean_checks"]),(1,1.9,2))
        self.assertEqual(summarize([self.row],20,False)["shortest"],1)
        fixed = summarize([self.row],0,False)
        self.assertEqual((fixed["feasible"],fixed["infeasible"],fixed["mean_ratio"]),(0,1,None))
        second = deepcopy(self.row)
        second["plans"] = second["plans"][2:]
        fixed = summarize([self.row,second],2,False)
        self.assertEqual(fixed["mean_minimum_ratio"],2)
        self.assertEqual((fixed["feasible"],fixed["infeasible"],fixed["mean_ratio"]),(1,1,1.9))
