"""Bind score and path verification to their own exact inputs."""
from copy import deepcopy
import gzip
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from experiments.budgets_report import reference, compare, summarize


class Compare(unittest.TestCase):
    def test_duplicate_records(self):
        from experiments.deadlines_report import _read
        with TemporaryDirectory() as d:
            path = Path(d)/"record.gz"
            data = gzip.compress(b'{"checks":10,"checks":15}')
            path.write_bytes(data)
            with self.assertRaises(ValueError):
                _read(path,sha256(data).hexdigest())

    def test_audit_and_headers(self):
        meta = {"info":dict(view="raw",maps={"map":"x"},protocol="p",sites=[1,2])}
        with TemporaryDirectory() as d:
            root = Path(d)
            targets = {str(k):dict(digest=str(k+1)) for k in (1,2)}
            output = {k:dict(digest=v["digest"],target=int(k),pairs=1)
                      for k,v in targets.items()}
            for kind in ("valid","target","digest","pairs","columns"):
                text = ("s,t,checks,length\n1,2,0,125\n2,1,1,100"+
                        (",77" if kind=="columns" else "")+"\n").encode("ascii")
                stamp = sha256(text).hexdigest()
                checks = deepcopy(output)
                if kind in checks["1"]:
                    checks["1"][kind] = 3
                control = dict(view="raw",maps={"map":"x"},protocol="p",chains=None,
                               targets=checks,frontier_sha256=stamp,subset=False,exported_sha256="123")
                (root/"raw-audit.json").write_text(json.dumps(control))
                (root/"raw-frontier.csv").write_bytes(text)
                if kind=="valid":
                    scores,h = reference(root,meta,None,targets,"123")
                    self.assertEqual((h,scores[2,1]),(stamp,[(1,100)]))
                else:
                    with self.subTest(kind=kind),self.assertRaises(ValueError):
                        reference(root,meta,None,targets,"123")

    def test_frontier_order(self):
        outcome = dict(checks=0,length=125)
        row = dict(s=1,t=2,opt=100,mandatory=0,
                   plans=[outcome,dict(checks=1,length=100)])
        old = dict(row,base={"2":{"checks":2}},best={"2":outcome})
        example = [(2,100),(1,100),(0,125)]
        compare(row,old,example)
        for bad in (example[1:],example[::-1],example+[(0,126)],[(2,100),(1,100),(0,124)]):
            with self.subTest(bad=bad),self.assertRaises(ValueError):
                compare(row,old,bad)
        row["plans"].pop()
        with self.assertRaises(ValueError):
            summarize([row],21,True)
