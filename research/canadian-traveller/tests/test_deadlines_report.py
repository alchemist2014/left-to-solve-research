"""Check the ordered-trip archive and its offline summary on directed cycles."""
from copy import deepcopy
import unittest

from checks.deadline import graph
from ctp.fast_deadline import Problem, Source, Target
from experiments.deadlines import RATIOS, analyze
from experiments.deadlines_report import summarize, validate_rows


def trips(*, split=False, scale=1):
    # 0->1->2->3 costs 20. A detour costs 21 and its first link is free
    # to inspect. Splitting the detour leaves one unavoidable remote check.
    edges = [(0,1,5), (1,2,5), (2,3,10), (3,0,15)]
    if split:
        edges += [(0,4,11), (4,3,10)]
    else:
        edges += [(0,3,21), (1,0,5)]
    sites = list(range(5 if split else 4))
    net = graph(len(sites), [(u,v,w*scale,1) for u,v,w in edges])
    rows = []
    for t in sites:
        index = Target(net,t,sites)
        for s in sites:
            if s != t:
                rows.append(analyze(Problem(index,Source(net,s)),s,t))
    return rows,sites


def forward(rows):
    return next(r for r in rows if (r["s"],r["t"]) == (0,3))


class Archive(unittest.TestCase):
    def setUp(self):
        self.rows,self.sites = trips()

    def test_all_orderings_of_the_same_archive_are_accepted(self):
        for split in (False,True):
            rows,sites = trips(split=split)
            validate_rows(rows[::-1],sites[::-1])

    def test_requires_each_directed_pair_once(self):
        for rows in ([], self.rows[:-1], self.rows+[self.rows[0]],
                     self.rows[:-1]+[self.rows[0]]):
            with self.subTest(size=len(rows)), self.assertRaises(ValueError):
                validate_rows(rows,self.sites)
        for sites in (self.sites+[0], [False,1,2,3]):
            with self.subTest(sites=sites), self.assertRaises(ValueError):
                validate_rows(self.rows,sites)

    def test_metadata_and_witness_types(self):
        for key,value in (("s",False), ("s",3), ("t",6), ("t",3.0), ("opt",0),
                          ("opt",20.0), ("mandatory",-1), ("mandatory",False),
                          ("fallbacks",-1), ("fallbacks",0.0), ("labels",None)):
            with self.subTest(key=key,value=value), self.assertRaises(ValueError):
                rows = deepcopy(self.rows)
                forward(rows)[key] = value
                validate_rows(rows,self.sites)
        for field,value in (("length",21.0), ("checks",False), ("checks",-1),
                            ("path",[]), ("path",[False]), ("path",[-1]),
                            ("path",(4,)), ("digest","f"*63), ("digest","g"*64)):
            with self.subTest(field=field,value=value), self.assertRaises(ValueError):
                rows = deepcopy(self.rows)
                forward(rows)["best"]["1.05"][field] = value
                validate_rows(rows,self.sites)

    def test_complete_sweeps_and_nonnegative_integer_label_counts(self):
        for group in ("base","best","labels"):
            for change in ("missing","extra"):
                with self.subTest(group=group,change=change), self.assertRaises(ValueError):
                    rows = deepcopy(self.rows)
                    values = forward(rows)[group]
                    if change == "missing":
                        del values["arrival"]
                    else:
                        values["1.1"] = values["1.10"]
                    validate_rows(rows,self.sites)
        for value in (-1,False,0.0):
            with self.subTest(value=value), self.assertRaises(ValueError):
                rows = deepcopy(self.rows)
                forward(rows)["labels"]["arrival"] = value
                validate_rows(rows,self.sites)

    def test_cap_is_exact_even_beyond_binary_float_precision(self):
        rows,sites = trips(scale=2**50)
        validate_rows(rows,sites)
        forward(rows)["best"]["1.05"]["length"] += 1
        with self.assertRaises(ValueError):
            validate_rows(rows,sites)

    def test_price_and_clear_length_dominance(self):
        for group,arm,field,value in (
            ("base","2","path",[4]),
            ("base","2","length",21),
            ("best","1.05","length",19),
            ("best","1","checks",3),              # above the fixed route
            ("base","1.05","checks",1),           # rises again at 1.10
            ("best","1.10","checks",1),           # rises after 1.05
            ("best","arrival","checks",1),        # a feasible arm did better
            ("best","1.05","checks",2),           # ties the shorter base
            ("best","1.10","length",22),          # ties the shorter prior optimum
            ("best","arrival","length",22),
        ):
            with self.subTest(group=group,arm=arm,field=field), self.assertRaises(ValueError):
                rows = deepcopy(self.rows)
                forward(rows)[group][arm][field] = value
                validate_rows(rows,self.sites)


class Summary(unittest.TestCase):
    def test_ordered_trip_means_and_counts(self):
        rows,sites = trips()
        validate_rows(rows,sites)
        report = summarize(rows)
        self.assertEqual(set(report),set(RATIOS))
        # Only 0->3 and 1->3 benefit at g=2. Their reverse trips stay shortest.
        expected = dict(n=12,total=0,baseline_total=2,zero=12,improved=2,
                        p95=0,max=0,longer=2,at_floor=12,mean=0)
        for key,value in expected.items():
            self.assertEqual(report["2"][key],value,key)
        self.assertAlmostEqual(report["2"]["mean_ratio"],(10+21/20+26/15)/12)
        self.assertEqual(report["1"]["total"],3)
        self.assertEqual(report["1"]["p95"],2)
        self.assertEqual(report["1"]["at_floor"],10)
        self.assertAlmostEqual(report["1"]["mean"],3/12)

    def test_nearest_rank_and_nonzero_arrival_minimum(self):
        rows,sites = trips(split=True)
        validate_rows(rows,sites)
        report = summarize(rows)
        # Rank 19 of 20 is zero even though the last trip costs two.
        self.assertEqual(report["1"]["p95"],0)
        self.assertEqual(report["1"]["max"],2)
        self.assertEqual(report["1"]["at_floor"],19)
        for arm in ("1.05","arrival"):
            with self.subTest(arm=arm):
                self.assertEqual(report[arm]["at_floor"],20)
                self.assertEqual(report[arm]["zero"],19)
                self.assertEqual(report[arm]["improved"],1)
                self.assertEqual(report[arm]["total"],1)
                self.assertEqual(report[arm]["baseline_total"],2)
                self.assertEqual(report[arm]["max"],1)
                self.assertAlmostEqual(report[arm]["mean"],1/20)
                self.assertAlmostEqual(report[arm]["mean_ratio"],(19+21/20)/20)
