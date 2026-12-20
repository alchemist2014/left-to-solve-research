"""Small archive invariants for the single-closure road experiment."""
from copy import deepcopy
import unittest

from checks.deadline import graph
from experiments.deadlines import validate, analyze, RATIOS
from ctp.fast_deadline import Source, Target, Problem


class Study(unittest.TestCase):
    def test_dominated_tie_and_bad_counts(self):
        net = graph(2,[(0,1,10,1),(0,1,11,1)])
        p = Problem(Target(net,1,[0]),Source(net,0))
        row = analyze(p,9,10)
        for field,value in (("s",True),("mandatory",False),("labels",{}),("fallbacks",-1)):
            with self.assertRaises(ValueError):
                validate(dict(row,**{field:value}),p)
        item = row["best"]["2"]
        item.update(length=11,path=[1])
        with self.assertRaises(ValueError):
            validate(row,p)

    def test_witness_and_charges(self):
        net = graph(4,[(0,1,99,3),(1,3,1,3),(0,2,99,3),(2,3,1,3)])
        p = Problem(Target(net,3,[0]),Source(net,0))
        row = analyze(p,12,15)
        self.assertEqual((row["opt"],row["s"],row["t"]),(100,12,15))
        self.assertEqual(row["best"]["2"]["checks"],1)
        self.assertEqual(row["best"]["3"]["checks"],0)
        self.assertEqual(set(row["base"]),set(RATIOS))
        validate(row,p)
        for field,value in (("checks",1.0),("checks",0),("length",201),
                            ("path",[0]),("digest","d"*64)):
            copy = deepcopy(row)
            copy["best"]["2"][field] = value
            with self.assertRaises(ValueError):
                validate(copy,p)
        row["best"].pop("1")
        with self.assertRaises(ValueError):
            validate(row,p)
