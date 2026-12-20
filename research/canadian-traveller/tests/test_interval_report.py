"""Paired budgets and a two-target interval evidence fixture."""
from copy import deepcopy
from hashlib import sha256
import json
import unittest

from experiments.intervals import CAPS
from experiments import intervals_report as report


def row(s=1,t=2,cap=10000,*points):
    if not points:
        points=((1,16),(2,10))
    return dict(s=s,t=t,cap=cap,opt=10,mandatory=0,surcharge=0,labels=3,
                base=2,floor=0,plans=[dict(checks=q,length=w,path=[i],
                digest=sha256(str(i).encode()).hexdigest()) for i,(q,w) in enumerate(points)])


class IntervalReport(unittest.TestCase):
    def test_common_subset_and_moving_minimum(self):
        a=[row(1,2,0,(1,13),(2,10)),row(2,1,0,(2,10))]
        b=[row(2,1,10000,(1,15),(2,10)),row(1,2,10000,(1,10))]
        report.compare_sets(a,b)
        fixed=report.paired(a,b,1)
        self.assertEqual((fixed["common"],fixed["new"],fixed["shorter"]),(1,1,1))
        self.assertEqual(fixed["mean_ratio_before"],1.3)
        self.assertEqual(fixed["mean_ratio_after"],1)
        self.assertAlmostEqual(fixed["mean_km_saved"],3/100000)
        empty=report.paired(a,b,0)
        self.assertEqual(empty["common"],0)
        self.assertIsNone(empty["mean_km_saved"])
        d=report.describe(b,a)
        self.assertEqual(d["minimum"]["total"],2)
        self.assertEqual(d["minimum"]["longer_than_segment_optimum"],1)
        self.assertEqual(d["minimum"]["shorter_than_segment_optimum"],1)
        self.assertEqual(d["fixed"]["1"]["feasible"],2)
        self.assertEqual(d["vs_segment"]["1"],fixed)
        for bad in (b[:1],b+[b[0]],[b[0],dict(b[1],s=4)],
                    [b[0],dict(b[1],base=3)],[b[0],row(1,2,10000,(1,14),(2,10))],
                    [row(2,1,10000,(0,10)),b[1]]):
            with self.assertRaises(ValueError):
                report.compare_sets(a,bad)

    def test_full_inclusive_budget_overlap(self):
        a=[row(1,2,0,(5,18),(7,13),(21,10))]
        b=[row(1,2,10000,(1,19),(5,15),(6,13),(21,10))]
        report.compare_sets(a,b)
        for missing in (2,3):
            damaged=deepcopy(b)
            damaged[0]["plans"].pop(missing)
            with self.assertRaises(ValueError):
                report.compare_sets(a,damaged)
        report.compare_sets([row(1,2,0,(30,10))],b)
        with self.assertRaises(ValueError):
            report.compare_sets([row(1,2,0,(0,14))],[row(1,2,10000,(0,13))])

    def test_audit_record_aggregation(self):
        rows=[row(1,2,c) for c in CAPS]
        variants={str(c or "full"):dict(report.totals([r]),labels=3,steps=2,
                         raw_ids=4,search_labels=6,passes=1) for c,r in zip(CAPS,rows)}
        summary=report.audit_totals(rows,variants)
        self.assertEqual(summary["raw_ids"],16)
        self.assertEqual(summary["steps"],8)
        self.assertEqual(summary["labels"],12)
        for change in (dict(labels=2),dict(raw_ids=2),dict(steps=3),
                       dict(steps=2.0),dict(search_labels=-1),dict(base=1),
                       dict(passes=0),dict(search_labels=2),dict(passes=5)):
            bad=deepcopy(variants)
            bad["full"].update(change)
            with self.assertRaises(ValueError):
                report.audit_totals(rows,bad)

    def test_score_binding_and_key_order(self):
        rows=[row(s,t,cap) for s,t in [(1,2),(2,1)] for cap in CAPS]
        scores=[dict(s=s,t=t,cap=cap,opt=10,mandatory=0,surcharge=0,base=2,
                     floor=0,scores=[[1,16],[2,10]]) for s,t in [(2,1),(1,2)] for cap in CAPS]

        def encode(items):
            return b"".join(json.dumps(item).encode()+b"\n" for item in items)

        def hashes(items):
            return {str(t):sha256(encode([r for r in items if r["t"]==t])).hexdigest()
                    for t in (1,2)}

        report.match_scores(rows,encode(scores),hashes(scores))
        for edit in (lambda a:a.pop(0),lambda a:a.reverse(),lambda a:a.append(a[-1]),
                     lambda a:a[0].update(opt=10.0),lambda a:a[1].update(surcharge=True),
                     lambda a:a[3]["scores"][1].__setitem__(1,11),
                     lambda a:a[5]["scores"].pop()):
            copy=deepcopy(scores)
            edit(copy)
            with self.assertRaises(ValueError):
                report.match_scores(rows,encode(copy),hashes(copy))
        with self.assertRaises(ValueError):
            report.match_scores(rows,encode(scores),dict(hashes(scores),**{"1":"0"*64}))
        bad=encode(scores).replace(b'"s": 2',b'"s": 2, "s": 2',1)
        with self.assertRaises(ValueError):
            report.match_scores(rows,bad,hashes(scores))

    def test_baseline_floor_and_full_price(self):
        r=row(1,2,0)
        old=dict(s=1,t=2,opt=10,mandatory=0,base={"2":{"checks":2}},
                 best={"2":r["plans"][0],"arrival":{"checks":0}})
        report.check_baseline(r,old)
        for a,b in ((dict(r,floor=42),old),
                    (dict(r,floor=42),dict(old,best={"2":r["plans"][0],
                                                   "arrival":{"checks":42}})),
                    (dict(r,floor=1),old),(dict(r,base=1),dict(old,base={"2":{"checks":1}})),
                    (dict(r,opt=9),old),(dict(r,t=3),old)):
            with self.assertRaises(ValueError):
                report.check_baseline(a,b)

    def test_totals_and_ranges(self):
        rows=[row(s,t,cap) for s,t in [(1,2),(2,1)] for cap in CAPS]
        totals=report.totals(rows)
        self.assertEqual(totals["plans"],16)
        self.assertEqual(totals["rows"],8)
        self.assertEqual(totals["checks"],24)
        self.assertEqual(totals["minimum"],8)
        self.assertEqual(totals["length"],128)
        self.assertEqual(totals["base"],16)
        self.assertEqual(totals["surcharge"],0)
        self.assertEqual(totals["floor"],0)
        table=report.table(rows+[row(1,2,0)])
        self.assertEqual(len(table.splitlines()),19)
        self.assertIn(b"segment",table)
        self.assertIn(b"250m",table)
        self.assertIn(b"full",table)
        self.assertEqual(table,report.table([row(1,2,0)]+rows[::-1]))
