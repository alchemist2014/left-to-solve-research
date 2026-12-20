from copy import deepcopy
from itertools import product
import unittest

from experiments.fewer_report import (rows_for_group, pair_delta, selected_pilot,
                                       audit_pilot, reductions, pilot_code)
from ctp.certified import PRICES


class Summary(unittest.TestCase):
    @staticmethod
    def rows():
        group = []
        for i in range(1,21):
            r = dict(s=i,t=21,opt=10,baseline=12)
            a = dict(cost=10+i,walked=10+i,queries=i,hits=0,found=i%3,query_visits=1,stops=1)
            for name in PRICES:
                r[name] = a.copy()
            for name in ("whole","safe","cautious","local"):
                r[name] = dict(a,queries=10,cost=10,walked=10)
            group.append(r)
        return group

    def test_distances_and_queries(self):
        rows = self.rows()
        view = rows_for_group(rows)
        a = view["arms"]["scale3"]
        self.assertEqual((a["queries_mean"],a["queries_p95"],a["queries_max"]),(10.5,19,20))
        self.assertEqual((a["mean"],a["p95"],a["max"]),(2.05,2.9,3))
        self.assertEqual((a["more_checks"],a["fewer_checks"],a["same_checks"]),(10,9,1))
        self.assertEqual((a["worst"]["s"],a["worst"]["t"]),(20,21))
        self.assertEqual(view["pairs"],20)
        self.assertEqual((a["found"],a["pair_found"],a["hits"]),(21,14,0))
        delta = pair_delta(rows,"scale3","whole")
        self.assertEqual(delta["mean_checks"],0.5)
        self.assertEqual(delta["fewer"],9)
        self.assertEqual(delta["shorter"],0)
        self.assertEqual(delta["longer"],20)
        self.assertAlmostEqual(delta["mean_ratio"],1.05)

    def test_pilot_ids_include_sweep(self):
        self.assertEqual(pilot_code("base",4,65536),"plain")
        self.assertIsNone(pilot_code("base",4,128))
        self.assertEqual(pilot_code("len",27,65536),"scale8")
        self.assertEqual(pilot_code("flat",27,65536),"flat100")
        self.assertEqual(pilot_code("flat",30,65536),"flat500")
        self.assertIsNone(pilot_code("grid",12,65536))

    def test_detect_mutated_or_missing_pilot(self):
        data = self.rows()
        sample = {(r["s"],r["t"],m):(10,10+i,5,i,0,1)
                  for i,r in enumerate(data,1) for m in PRICES}
        for r,m in product(data,PRICES):
            r[m].update(moves=5)
        self.assertEqual(audit_pilot(data,sample),140)
        bad = deepcopy(data)
        bad[8]["scale16"]["query_visits"] = 3
        with self.assertRaises(ValueError):
            audit_pilot(bad,sample)
        with self.assertRaises(ValueError):
            audit_pilot(data[:-1],sample)
        with self.assertRaises(ValueError):
            audit_pilot(data+data[:1],sample)

    def test_repeated_or_mismatched_candidate(self):
        from experiments.fewer_report import match_candidates
        rows = [dict(case="pooled",**r) for r in self.rows()]
        match_candidates(rows,reversed(rows))
        for bad in (rows[1:],rows+[rows[3]],[{**rows[0],"t":99}]+rows[1:],
                    [dict(rows[0],t=float(rows[0]["t"]))]+rows[1:]):
            with self.assertRaises(ValueError):
                match_candidates(rows,bad)
        with self.assertRaises(ValueError):
            match_candidates(rows+[rows[3]],rows)

    def test_fixed_pilot(self):
        for name in ("original","compressed"):
            rows = selected_pilot(name)
            self.assertEqual(len(rows),600*7)
            self.assertEqual(len(reductions(name)),49)
