"""Offline checks for the retrospective protocol."""
import unittest
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from ctp.graph import Graph
from experiments.study import scenarios, endpoints, reverse_dist, decode, seed_for, walk_cost


class Study(unittest.TestCase):
    def test_distinct_default_outputs(self):
        from experiments.run_study import options
        from experiments.study import LOCAL
        self.assertEqual(options(["runner"]).out, LOCAL / "full")
        self.assertEqual(options(["runner","--two-way"]).out, LOCAL / "reversible")
        self.assertEqual(options(["runner","--out","foo"]).out, Path("foo"))

    def test_scenario_membership_hashes(self):
        from experiments.run_study import scenario_hashes
        values = scenario_hashes({"a":{7,2,11},"b":[]})
        self.assertEqual(values,{"a":sha256(b"[2,7,11]").hexdigest(),
                                 "b":sha256(b"[]").hexdigest()})
        self.assertEqual(values,scenario_hashes({"b":set(),"a":[11,2,7]}))
        self.assertNotEqual(values,scenario_hashes({"a":[11,2,9],"b":[]}))

    def test_full_reference_bound_to_run(self):
        from experiments import run_study
        from experiments.directed import full_reference
        from experiments.raw import digest
        from experiments.study import BUDGET, REPLICATES
        with TemporaryDirectory() as d:
            root = Path(d)
            exe = root/"runner"
            exe.write_bytes(b"mock")
            args = run_study.options([str(exe),"--out",d])
            graph = Graph(2,[(0,1,1),(0,1,3)])
            sites,cases = [0,1],{"clear":set(),"storm":{1}}
            inputs = {"edges.tsv":"mock"}
            def fake(t):
                path = root/f"target-{t}.csv"
                path.write_text(str(t))
                return t,{"rows":2},digest(path)
            with patch.object(run_study,"options",return_value=args), \
                 patch.object(run_study,"input_hashes",return_value=inputs), \
                 patch.object(run_study,"load_inputs",return_value=(graph,[],sites,cases)), \
                 patch.object(run_study,"init_worker"), \
                 patch.object(run_study,"one_target",side_effect=fake):
                run_study.main()
            data = json.loads((root/"manifest.json").read_text())
            self.assertEqual(data["runner"],digest(exe))
            self.assertEqual(data["inputs"],inputs)
            self.assertEqual((data["budget"],data["replicates"]),(BUDGET,REPLICATES))
            self.assertEqual(data["view"],"full")
            self.assertEqual(data["scenarios"],run_study.scenario_hashes(cases))
            self.assertEqual(data["graph"],digest(root/"graph.txt"))
            self.assertEqual(set(json.loads((root/"run.json").read_text())),{"0","1"})
            full_reference(root,sites,cases,inputs)
            for changed in (([0,1,2],cases,inputs),
                            (sites,{**cases,"storm":{0}},inputs),
                            (sites,cases,{"edges.tsv":"other"})):
                with self.assertRaises(ValueError):
                    full_reference(root,*changed)
            for name in ("target-0.csv","graph.txt","manifest.json"):
                path = root/name
                before = path.read_bytes()
                path.write_bytes(before+b"x")
                with self.assertRaises(ValueError):
                    full_reference(root,sites,cases,inputs)
                path.write_bytes(before)

    def test_order_and_unique_vertices(self):
        self.assertEqual(endpoints([{"node":"2"},{"node":"1"},{"node":"2"}]), [1,2])
        self.assertNotEqual(seed_for(1,2,0),seed_for(2,1,0))
        self.assertNotEqual(seed_for(1,2,0),seed_for(1,2,1))

    def test_ties_and_sensitivity(self):
        reports = [dict(id="0", date="2017-09-21", edge25="-1", edge50="11",
                        edge100="11", way="8", ambiguous="1"),
                   dict(id="1", date="2017-09-22", edge25="12", edge50="12",
                        edge100="12", way="9", ambiguous="0")]
        alts = [dict(report="0",edge="11",meters="31",way="8"),
                dict(report="0",edge="15",meters="32",way="8"),
                dict(report="0",edge="20",meters="33",way="3")]
        cases = scenarios(reports,alts)
        self.assertEqual(cases["pool50"],{11,12})
        self.assertEqual(cases["pool25"],{12})
        self.assertEqual(cases["strict50"],{12})
        self.assertEqual(cases["alternate50"],{20,12})
        self.assertEqual(cases["2017-09-21"],{11})
        self.assertFalse(cases["clear"])

    def test_direction(self):
        g = Graph(3,[(0,1,20),(1,2,5),(0,2,30)])
        flags = [(1,0),(1,0),(1,1)]
        self.assertEqual(reverse_dist(g,flags,2,set())[0],25)
        self.assertEqual(reverse_dist(g,flags,0,set())[2],30)
        self.assertEqual(reverse_dist(g,None,0,set())[2],25)
        self.assertIsNone(reverse_dist(g,flags,0,{2})[2])
        self.assertEqual(walk_cost(g, flags, 2,0,set(),[3]),(30,0,0))
        self.assertEqual(walk_cost(g, flags, 2,0,{2},[-3,2,1]),(25,1,2))
        with self.assertRaises(ValueError):
            walk_cost(g, flags, 2,0,{2},[3])

    def test_reversible_projection(self):
        from experiments.study import project
        g = Graph(4, [(0,1,1),(1,2,1),(1,3,2),(1,3,1)])
        flags = [(0,0),(0,1),(1,1),(1,1)]
        graph, f, blocked = project(g, flags, {"a":{1,3},"b":{0}})
        self.assertEqual(graph.n,4)
        self.assertEqual(graph.edges, ((1,3,2),(1,3,1)))
        self.assertEqual(f,[(1,1),(1,1)])
        self.assertEqual(blocked,{"a":{1},"b":set()})
        self.assertIsNone(reverse_dist(graph,f,3,set())[2])

    def test_protocol(self):
        self.assertEqual(decode("7 30 1 3 -3 2 1",7),(30,1,[-3,2,1]))
        for malformed in ("8 30 1 3 -3 2 1","7 30 1 4 -3 2 1",
                          "7 30 0 3 -3 2 1","7 30 0 2 0 1"):
            with self.assertRaises(ValueError):
                decode(malformed,7)


if __name__ == "__main__":
    unittest.main()
