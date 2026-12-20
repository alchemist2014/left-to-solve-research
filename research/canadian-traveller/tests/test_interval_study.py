"""Evidence for all ranges, including report boundary fingerprints."""
from copy import deepcopy
from hashlib import sha256
import unittest

from experiments.intervals import CAPS, analyze, fingerprint, validate, validate_target
from tests.test_intervals import MIXED, fixture, view


class Study(unittest.TestCase):
    def setUp(self):
        self.fix=fixture(MIXED,0,4)
        self.p=view(self.fix,6)
        self.row=analyze(self.p,0,4)

    def test_boundaries_and_surcharge(self):
        self.assertEqual(CAPS,(10000,25000,50000,None))
        self.assertEqual(fingerprint(((1,2),(3,))),sha256(b"1,2 3").hexdigest())
        self.assertNotEqual(fingerprint(((1,2),(3,))),fingerprint(((1,),(2,3))))
        self.assertEqual(fingerprint(()),sha256(b"").hexdigest())
        self.assertEqual((self.row["cap"],self.row["mandatory"],self.row["surcharge"],
                          self.row["base"],self.row["floor"]),(6,0,0,1,0))
        self.assertEqual(self.row["plans"][-1]["digest"],sha256(b"2,3").hexdigest())
        validate(self.row,self.p)
        for name,new in [("cap",7),("cap",True),("surcharge",-1),("base",0),
                         ("floor",1),("base",1.0),("labels",1),("other",0)]:
            with self.subTest(name=name),self.assertRaises(ValueError):
                validate(dict(self.row,**{name:new}),self.p)
        for key,value in (("length",11),("digest",fingerprint(((2,),(3,)))),
                          ("path",[19]),("checks",2),("path",[])):
            item=deepcopy(self.row)
            item["plans"][-1][key]=value
            with self.subTest(key=key),self.assertRaises(ValueError):
                validate(item,self.p)

    def test_exact_coverage(self):
        rows=[analyze(view(self.fix,cap),0,4) for cap in CAPS]
        stats=validate_target(rows,{0,4},4)
        self.assertEqual(stats["plans"],8)
        self.assertEqual(stats["labels"],sum(a["labels"] for a in rows))
        for invalid in (rows[:-1],rows+[rows[0]],rows[:-1]+[rows[0]],
                        [dict(rows[0],t=0)]+rows[1:],[dict(rows[0],cap=1)]+rows[1:],
                        [dict(rows[0],opt=9)]+rows[1:]):
            with self.assertRaises(ValueError):
                validate_target(invalid,{0,4},4)

    def test_swapped_endpoints_and_missing_extremes(self):
        with self.assertRaises(ValueError):
            validate(dict(self.row,s=4,t=0),self.p)
        rows=[analyze(view(self.fix,cap),0,4) for cap in CAPS]
        for i,which in ((1,0),(3,-1)):
            damaged=deepcopy(rows)
            damaged[i]["plans"].pop(which)
            with self.assertRaises(ValueError):
                validate_target(damaged,{0,4},4)
