import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from experiments.advance_replay import parse, audit, hazards, reusable, records
from experiments.raw import link_archive


class Replay(unittest.TestCase):
    def test_reuse_includes_incident_links_at_stranding(self):
        with TemporaryDirectory() as d:
            path = Path(d)/"g"
            path.write_text("7 6\n0 1 1 1 1\n0 2 1 1 0\n3 2 1 1 0\n"
                            "3 4 1 1 0\n4 5 1 1 0\n2 6 1 1 0\n")
            g = link_archive(path)
            closed = {2,5}
            history = []
            row = audit(g,0,6,closed,hazards(g,closed),
                        (None,[0,0,1],[(0,3)]),True,history)
            self.assertEqual((row["end"],row["found"]),(2,2))
            seen,checks = history[0]
            self.assertEqual((seen,checks),({0,1,2},{3}))
            self.assertTrue(reusable(g,seen,checks,{4}))
            for change in ({3},{2},{0},{1},{4,5}):
                self.assertFalse(reusable(g,seen,checks,change))

    def test_reproducible_gzip(self):
        from experiments.advance import write_records
        with TemporaryDirectory() as d:
            a,b = Path(d)/"a.gz",Path(d)/"b.gz"
            rows = [{"case":"clear","s":1,"t":3}]
            for path in (a,b):
                write_records(path,rows)
                self.assertEqual(list(records(path)),rows)
                self.assertEqual(path.read_bytes()[4:8],bytes(4))
            self.assertEqual(a.read_bytes(),b.read_bytes())

    def test_replay_rechecks_inputs_before_saving(self):
        from experiments import advance_replay as replay
        from experiments.raw import digest
        sites,cases = [0,1],{"pool50":[]}
        with TemporaryDirectory() as d:
            root = Path(d)
            runner = root/"runner"
            runner.write_text("fixed")
            graph = root/"raw.txt"
            graph.write_text("2 1\n0 1 1 1 1\n")
            mapping = root/"raw.json"
            mapping.write_text(json.dumps(dict(road=digest(graph),vertices=2,edges=1,
                                                sites={0:0,1:1},cases=cases)))
            src = root/"advance.jsonl.gz"
            replay.write_records(src,[dict(case="pool50",s=s,t=1-s,opt=1) for s in sites])
            ref = root/"advance-manifest.json"
            ref.write_text(json.dumps(dict(**replay.study_inputs(sites,cases,{}),
                                           view="compressed",arms=list(replay.ARMS),
                                           results=digest(src))))
            def alter_during_replay(function,work):
                out = work[0][5]
                files = {}
                for t,batch in work[0][3]:
                    target = out/f"{t}.jsonl.gz"
                    replay.write_records(target,batch)
                    files[target.name] = digest(target)
                changed.write_bytes(before+b" ")
                return [(12,12,files)]
            with patch("sys.argv",["replay",str(runner),"--raw"]), \
                 patch.object(replay,"LOCAL",root), \
                 patch.object(replay,"settings",return_value=(sites,cases)), \
                 patch.object(replay,"input_hashes",return_value={}), \
                 patch.object(replay,"save") as save, \
                 patch.object(replay,"ProcessPoolExecutor") as executor:
                executor.return_value.__enter__.return_value.map.side_effect = alter_during_replay
                for changed in (src,ref,mapping,runner,graph):
                    before = changed.read_bytes()
                    with self.subTest(file=changed.name):
                        with self.assertRaisesRegex(ValueError,"changed"):
                            replay.main()
                        save.assert_not_called()
                        self.assertFalse((root/"original"/"manifest.json").exists())
                    changed.write_bytes(before)

    def test_wire_protocol(self):
        self.assertEqual(parse("4 -1 1 3 1 0 2",4), (None,[3],[(0,2)]))
        for record in ("", "4 -1 -1 3 1 0 2","5 -1 1 3 1 1 1",
                       "4 -1 1 3 1 1", "4 1 9 3 1 1 1","4 -2 1 3 0"):
            with self.assertRaises(ValueError):
                parse(record,4)

    def test_audit(self):
        with TemporaryDirectory() as d:
            p=Path(d)/"roads"
            p.write_text("3 3\n0 1 1 1 0\n1 2 1 1 0\n0 2 4 1 0\n")
            g = link_archive(p)
            closed = {1}
            bad = hazards(g,closed)
            def result(outcome, record, checks):
                return audit(g,0,2,closed,bad,(outcome,record,checks),True)
            self.assertEqual(result(4,[2],[(0,1)])["hits"],1)
            self.assertIsNone(result(None,[0],[])["cost"])
            self.assertEqual(result(None,[0],[])["found"],1)
            for args in [(2,[0,1],[]),(4,[2],[(0,0)]),(4,[2],[(1,1)]),
                         (4,[2],[(0,1),(0,1)]),(3,[2],[]),(5,[2,0],[]),
                         (None,[2],[]),(4,[2],[(0,3)])]:
                with self.assertRaises(ValueError):
                    result(*args)
