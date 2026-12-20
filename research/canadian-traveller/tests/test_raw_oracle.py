from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
import json

try:
    import scipy
except ImportError:
    scipy=None


@unittest.skipIf(scipy is None,"optional SciPy verification environment")
class RawOracle(unittest.TestCase):
    def test_certified_inputs_bind_control(self):
        from checks.raw_oracle import replay_inputs
        from experiments.run_study import scenario_hashes
        from experiments.raw import digest
        from ctp.certified import MODES
        with TemporaryDirectory() as d:
            root = Path(d)
            (root/"original").mkdir()
            (root/"certified-original").mkdir()
            files = {"results":"certified-original.jsonl.gz",
                     "reference":"original.jsonl.gz","reference_manifest":"original/manifest.json",
                     "mapping":"raw.json","graph":"raw.txt"}
            for name in files.values():
                (root/name).write_text(name)
            (root/"raw.txt").write_text("2 1\n0 1 1 1 1\n")
            mapped = dict(road=digest(root/"raw.txt"),sites={"0":0,"1":1},
                          cases={"clear":[]},vertices=2,edges=1)
            (root/"raw.json").write_text(json.dumps(mapped))
            hashes = {k:digest(root/v) for k,v in files.items()}
            manifest = dict(**hashes,view="original",sites=[0,1],search_limit=128,
                            arms=list(MODES),scenarios=scenario_hashes(mapped["cases"]),
                            count_bound=None)
            path = root/"certified-original"/"manifest.json"
            path.write_text(json.dumps(manifest))
            replay_inputs(root,False,True)
            path.write_text(json.dumps({k:v for k,v in manifest.items() if k!="count_bound"}))
            with self.assertRaisesRegex(ValueError, "count_bound"):
                replay_inputs(root,False,True)
            for key in (*files,"view","sites","arms","scenarios","count_bound","search_limit"):
                path.write_text(json.dumps({**manifest,key:"bad"}))
                with self.subTest(key=key),self.assertRaises(ValueError):
                    replay_inputs(root,False,True)
            with self.assertRaises(ValueError):
                replay_inputs(root,True,True)

    def test_stranded_vertex_must_be_valid(self):
        from checks import raw_oracle
        with TemporaryDirectory() as d:
            p = Path(d)/"g"
            p.write_text("3 1\n0 2 1 1 0\n")
            with patch.object(raw_oracle,"G",raw_oracle.Dataset(p),create=True):
                def verify(v):
                    return raw_oracle.verify(("storm",[],{2:[(0,1,[v])]}))
                self.assertEqual(verify(1),("storm",{"optima":1,"stranded":1}))
                with self.assertRaisesRegex(ValueError, "incorrect stranded endpoint"):
                    verify(0)
                for v in (-2,3,True,1.0,"1",None):
                    with self.subTest(v=v),self.assertRaises(ValueError):
                        verify(v)

    def test_hashes_checked_against_replay(self):
        from checks.raw_oracle import replay_inputs
        from experiments.run_study import scenario_hashes
        from experiments.raw import digest
        from experiments.advance import ARMS
        from experiments.study import BUDGET
        with TemporaryDirectory() as d:
            root = Path(d)
            (root/"original").mkdir()
            names = {"results":"original.jsonl.gz","reference":"advance.jsonl.gz",
                     "mapping":"raw.json","graph":"raw.txt",
                     "reference_manifest":"advance-manifest.json"}
            for name in names.values():
                (root/name).write_text(name)
            (root/"raw.txt").write_text("2 2\n0 1 1 1 0\n1 0 2 1 0\n")
            mapping = dict(road=digest(root/"raw.txt"),sites={"0":0,"1":1},
                           cases={"storm":[1],"clear":[]},vertices=2,edges=2)
            (root/"raw.json").write_text(json.dumps(mapping))
            hashes = {k:digest(root/v) for k,v in names.items()}
            manifest = dict(**hashes,budget=BUDGET,arms=list(ARMS),view="original",sites=[0,1],
                            scenarios=scenario_hashes(mapping["cases"]))
            path = root/"original"/"manifest.json"
            path.write_text(json.dumps(manifest))
            replay_inputs(root,False)
            for key in (*names,"scenarios","budget","arms","view","sites"):
                path.write_text(json.dumps({**manifest,key:"changed"}))
                with self.subTest(key=key),self.assertRaises(ValueError):
                    replay_inputs(root,False)
            path.write_text(json.dumps(manifest))
            for name in names.values():
                path = root/name
                before = path.read_bytes()
                path.write_bytes(before+b" ")
                with self.subTest(name=name),self.assertRaises(ValueError):
                    replay_inputs(root,False)
                path.write_bytes(before)

    def test_parallel_must_take_min(self):
        from checks.raw_oracle import Dataset
        with TemporaryDirectory() as d:
            p=Path(d)/"g"
            p.write_text("3 3\n0 1 1 1 0\n0 1 5 1 0\n1 2 1 1 1\n")
            g=Dataset(p)
            self.assertEqual(list(g.labels(2,{})),[2,1,0])
            self.assertEqual(list(g.labels(2,{0})),[6,1,0])
            self.assertEqual(list(g.labels(2,{2})),[float('inf'),float('inf'),0])
            self.assertEqual(list(g.labels(0,{1})),[0,float('inf'),float('inf')])
