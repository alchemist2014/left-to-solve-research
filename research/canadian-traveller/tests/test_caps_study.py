"""Protocol, trace and receipt checks for the capped detour study."""
from copy import deepcopy
from fractions import Fraction
import gzip
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from ctp.certified import Plan
from checks.capped import RUNS
from experiments.caps import (ARMS, CODES, parse, read_hashed, validate, subject,
                              parse_receipt, candidate)
from tests.test_guarantee import TRAP


class Codes(unittest.TestCase):
    def test_sweep_and_study_agree(self):
        self.assertEqual(ARMS,("flexible","cap125","cap150","cap200","cap300","cap350",
                               "tight","loose","basic"))
        self.assertEqual(CODES,{name:RUNS[name] for name in ARMS})
        self.assertEqual(CODES["cap350"]["cap"],Fraction(7,2))
        self.assertEqual(CODES["tight"]["soft"],Fraction(23,20))
        self.assertEqual(CODES["loose"]["soft"],Fraction(27,20))

    def test_wire(self):
        row = "2 11 3 1 5 7 2 0 4 2 9 2 1 1 2 8 3"
        wire,stats = parse(row,2)
        self.assertEqual(wire,(11,[1,5,7],[(0,4),(2,9)]))
        self.assertEqual(stats,dict(searches=2,cutoffs=1,planned=1,plans=[8,3]))
        with self.assertRaises(ValueError):
            parse(row,3)
        for bad in ("","1 -1 0 0 0 0 0 0","2 3 -3 0","2 3 0 -4",
                    "2 3 0 0 0 0 0 -1",row[:-2],row+" 1"):
            with self.assertRaises(ValueError):
                parse(bad,2)

    def test_digest_and_row_source(self):
        with TemporaryDirectory() as d:
            path = Path(d)/"data.gz"
            x = gzip.compress(b'{"x": 888}\n')
            path.write_bytes(x)
            key = sha256(x).hexdigest()
            self.assertEqual(list(read_hashed(path,key)),[{"x":888}])
            path.write_bytes(gzip.compress(b'{"x": 999}\n'))
            with self.assertRaises(ValueError):
                list(read_hashed(path,key))

    def test_metadata(self):
        items = dict(physical_calls=15,logical_runs=36)
        self.assertEqual(parse_receipt(items,36),15)
        for wrong in (-1,0,None,True,"3",37):
            with self.assertRaises(ValueError):
                parse_receipt(dict(items,physical_calls=wrong),36)
        with self.assertRaises(ValueError):
            parse_receipt(items,32)
        with self.assertRaises(ValueError):
            parse_receipt(dict(items,logical_runs=36.0),36)
        with self.assertRaises(ValueError):
            parse_receipt(dict(items,scenarios={"a":1,"b":2}),36)

    def test_completion_and_invalid_counts(self):
        entry,seen = subject(TRAP,0,1,frozenset(),"cap125",lambda c:Plan(TRAP,1,c))
        self.assertEqual(entry["cost"],2)
        self.assertEqual(entry["queries"],1)
        self.assertEqual(entry["plans"],[16])
        self.assertTrue({0,1,2}<=seen)
        validate(entry,"cap125",1,2,"clear")
        for change in (dict(cost=3,walked=3),dict(end=0),dict(end=True),
                       dict(walked=2.0),dict(queries=0),dict(hits=1),
                       dict(query_visits=2),dict(found=1),dict(plans=[4]),
                       dict(stops=0,query_visits=0,searches=0),
                       dict(queries=2,searches=2),
                       dict(plans=[1,1]),dict(planned=2),dict(cutoffs=2),
                       dict(searches=True),dict(cost=None),dict(digest="")):
            with self.assertRaises(ValueError):
                validate(dict(entry,**change),"cap125",1,2,"clear")
        with self.assertRaises(ValueError):
            validate(entry,"basic",1,2,"clear")
        copy = deepcopy(entry)
        copy.update(cost=11,walked=11)
        validate(copy,"cap125",1,9,"pool50")
        with self.assertRaises(ValueError):
            validate(copy,"cap125",1,8,"pool50")
        with self.assertRaises(ValueError):
            validate(copy,"flexible",1,8,"clear")

    def test_reuse_matches_observations(self):
        record = dict(cost=1)
        pool = [(frozenset((1,3)),{1,2,3},record)]
        self.assertIs(candidate(pool,frozenset((1,3,4))),record)
        self.assertIsNone(candidate(pool,frozenset((1,2,3))))
        self.assertIsNone(candidate(pool,frozenset((1,))))
        self.assertIsNone(candidate([],frozenset()))
