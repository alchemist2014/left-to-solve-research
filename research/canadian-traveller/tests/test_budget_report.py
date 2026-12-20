"""End-to-end receipt handling on two tiny compressed trip archives."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from checks.deadline import graph
from experiments import budgets_report as reports


class BudgetReport(unittest.TestCase):
    def test_witness_file_digest_and_per_target_digests_are_distinct(self):
        net=graph(2,[(0,1,7,3)])
        sites={0:0,1:1}
        info=dict(view="compressed",sites=[0,1],maps={},protocol="tiny")
        meta=dict(info=info,extra=20,ratio=2,study="frozen")
        empty=sha256(b"").hexdigest()
        item=dict(checks=0,path=[0],length=7,digest=empty)
        with TemporaryDirectory() as temp:
            root=Path(temp)
            old=root/"old"
            old.mkdir()
            current,prior={},{}
            for t in (0,1):
                row=dict(s=1-t,t=t,opt=7,mandatory=1)
                for base,table,fields in (
                    (old,prior,dict(base={"2":item},best={"2":item})),
                    (root,current,dict(labels=2,plans=[item]))):
                    data=gzip.compress(json.dumps(dict(**row,**fields)).encode())
                    (base/f"{t}.jsonl.gz").write_bytes(data)
                    table[str(t)]=dict(digest=sha256(data).hexdigest(),labels=2,plans=1)
            (old/"manifest.json").write_text(json.dumps(dict(**info,chains=None,targets=prior)))
            doc=json.dumps(dict(**meta,targets=current)).encode()
            (root/"manifest.json").write_bytes(doc)
            receipt=json.dumps(dict(manifest=sha256(doc).hexdigest(),runner="1"*64,
                               exported="2"*64,view="compressed",pairs=2,plans=2,checks=0)).encode()
            (root/"witnesses.json").write_bytes(receipt)
            expected={(0,1):[(0,7)],(1,0):[(0,7)]}
            with (patch.object(reports,"inputs",return_value=(sites,meta)),
                  patch.object(reports,"network",return_value=(net,None,sites,info)),
                  patch.object(reports,"folder",return_value=root),
                  patch.object(reports,"single_folder",return_value=old),
                  patch.object(reports,"reference",return_value=(expected,"3"*64))):
                summary,table=reports.load(False,root)
            self.assertEqual(summary["replay"],sha256(receipt).hexdigest())
            self.assertEqual(summary["matched_points"],2)
            self.assertEqual(summary["table"],sha256(table).hexdigest())
            self.assertTrue(table.endswith(b"1,0,7,0,7\n"))
