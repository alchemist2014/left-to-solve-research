"""The paper uses the exact archived experiment and independent audit."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from experiments.continuation_table import table, match_oracle


class ContinuationTable(unittest.TestCase):
    def test_required_oracle(self):
        oracle=dict(archive="abc",replay_manifest="def",cases={"pool50":{"optima":2,"stranded":1}})
        data={"pool50":{"pairs":2,"arms":{"local":{"stranded":1}}}}
        match_oracle(data,oracle,"abc","def")
        for changes in (dict(archive="x"),dict(replay_manifest="y"),dict(cases={}),
                        dict(cases={"pool50":{"optima":3,"stranded":1}}),
                        dict(cases={"pool50":{"optima":2,"stranded":0}})):
            with self.assertRaises(ValueError):
                match_oracle(data,{**oracle,**changes},"abc","def")

    def test_replay_pins_runner_and_targets(self):
        from experiments.continuation_table import replay_manifest
        from experiments.raw import digest
        with TemporaryDirectory() as folder:
            root = Path(folder)
            target = root/"15.jsonl.gz"
            target.write_text("sample")
            manifest = root/"manifest.json"
            item = {"runner":"a"*64,"targets":{target.name:digest(target)},"view":"original"}
            manifest.write_text(json.dumps(item))
            expected = dict(view="original")
            self.assertEqual(replay_manifest(root,[15],expected),(digest(manifest),"a"*64))
            with self.assertRaises(ValueError):
                replay_manifest(root,[15],expected,runner="b"*64)
            for change in [dict(targets={}),dict(targets=None),dict(view="compressed"),
                           dict(runner="g"*64),dict(runner=""),dict(runner=None)]:
                manifest.write_text(json.dumps({**item,**change}))
                with self.subTest(change=change),self.assertRaises(ValueError):
                    replay_manifest(root,[15],expected)
            manifest.write_text(json.dumps(item))
            target.write_text("other")
            with self.assertRaises(ValueError):
                replay_manifest(root,[15],expected)

    def test_row_order(self):
        names = {"whole":"Full route", "optimal":"Next unavoidable","quarter":"Quarter",
                 "double":"Double","safe":"Shortest with checks",
                 "cautious":"Surcharge with checks","local":"Surcharge only"}
        a = {m:dict(queries_mean=11*i,queries_p95=20*i,mean=1.05) for i,m in enumerate(names,1)}
        rows = [line.split(" & ") for line in table(a,a)]
        self.assertEqual([(x[0],float(x[1]),int(x[4])) for x in rows],
                         [(v,11*i,20*i) for i,v in enumerate(names.values(),1)])

    def test_table_format(self):
        from ctp.certified import MODES
        a = {m:{"mean":1.0345,"stranded":0,"queries_mean":44.442,"queries_p95":165}
             for m in MODES}
        b = {m:{**v,"queries_mean":21.11} for m,v in a.items()}
        lines = list(table(a,b))
        self.assertEqual(len(lines),7)
        self.assertIn("44.4",lines[0])
        self.assertIn("21.1",lines[0])
