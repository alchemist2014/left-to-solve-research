"""End-to-end tests for the line-oriented compiled shared-list oracle."""
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest


@unittest.skipUnless(os.environ.get("CTP_SHARED"), "compile the shared oracle first")
class Service(unittest.TestCase):
    def setUp(self):
        # 61 terminal IDs are mandatory for the road loader. Only the first
        # two are queried in this synthetic component.
        self.tmp = TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.data = Path(self.tmp.name) / "tiny.txt"
        self.data.write_text("61 2 61 61 6\n" +
                             "".join(f"{x} {x} {x}\n" for x in range(61)) +
                             "0 1 10 3 3 3 0 1 2 0 8 9 0 1 2\n"
                             "0 1 15 3 3 3 3 4 5 0 6 9 0 6 9\n")

    def invoke(self, message, ok=True):
        proc = subprocess.run([os.environ["CTP_SHARED"], self.data],
                              input=message, text=True, capture_output=True, timeout=20)
        self.assertEqual(proc.returncode == 0, ok, proc.stderr)
        return [json.loads(row) for row in proc.stdout.splitlines()]

    def test_all_commands(self):
        self.assertEqual(self.invoke(
            "F 0 1\nC 0 1\nP 2 1 2\nF 0 1\nC 0 1\n"
            "P 2 4 5\nF 0 1\nB 0 1 1 0\nF 1 0\nT 0 1 2 0 2 2 2\n"
            "T 0 1 2 0 3 2 2\nP 0\nF 0 1\n"),
            [[10, -1, []], [0, 1, [[0, 2], [2, 2]]], 2, [10, 10, [0]],
             [], 2, [10, 15, [1]], [10, 10, [1, 2]], [10, 10, [0]], 1, 0, 0,
             [10, -1, []]])

    def test_reject_bad_input(self):
        for cmd in ("P -1", "P 2 5 5", "P 1 6", "C 0 0", "F 0 61", "B 0 1 50",
                    "T 0 1 2 0 2 0 2", "T 0 1 1 1 9", "F", "D 0 1"):
            with self.subTest(cmd=cmd):
                self.invoke(cmd + "\n", False)

    def test_chain_prices(self):
        from experiments.shared.search import Pool
        with Pool(os.environ["CTP_SHARED"],self.data,(0,1),1) as process:
            tasks=[(0,1,0,[(0,1,3),(0,2,5),(2,2,7)]),
                   (0,1,1,[]),(1,0,0,[(1,1,5)])]
            self.assertEqual(process.weigh(tasks),[
                [7,15,[[2,2]],[1]], [2,10,[[0,2]],[0]], [0,10,[],[0]]])
            self.assertEqual(process.events([(0,1,[1]),(0,1,[0]),(1,0,[0])]),
                             [[[2,2]],[[0,2]],[]])
        for msg in ["W 0 1 0 1 0 4 1","W 0 1 0 2 0 1 3 0 1 2",
                    "W 0 1 0 1 0 2 0","E 1 0 0"]:
            self.invoke(msg+"\n",False)

    def test_sparsify(self):
        from experiments.shared.search import Pool
        with Pool(os.environ["CTP_SHARED"],self.data,(0,1),2) as pool:
            for cap,price in [(0,14),(2,7),(None,7)]:
                pool.prepare([8,1,1,6,3,6],cap)
                row=pool.extend([(0,1,7,[])],[])[0]
                self.assertEqual(row[0],price)
                self.assertEqual(pool.weigh([(0,1,0,row[3])])[0][0],price)
                row=pool.extend([(0,1,7,[])],[0])[0]
                self.assertEqual(row,[0,10,[[0,2]],[]])
                row=pool.extend([(0,1,7,[(0,1,3)])],[0])[0]
                self.assertEqual(row[0],3)
                self.assertEqual(pool.weigh([(0,1,0,row[3])])[0][0],3)
        for cmd in ("G 0 1 1 1 1 1 1","M 0 1 7 0","L 0"):
            self.invoke(cmd+"\n",False)

    def test_iteration(self):
        from experiments.shared.model import Map
        from experiments.shared.search import Pool, discover
        table = Map([(0,1,2),(3,4,5)], [(0,0),(0,1),(1,0),(1,1)],
                    [8,1,1,6,3,6], (0,1))
        with Pool(os.environ["CTP_SHARED"], self.data, table.sites, 2) as process:
            results = process.run("F", [(0,1),(1,0)], [])
            self.assertEqual(results,[[10,-1,[]],[10,10,[0]]])
            self.assertEqual(process.prices([(0,1,[0]),(0,1,[1])]),
                             [[10,10,[1,2]],[10,15,[4,5]]])
            if not __import__("importlib.util").util.find_spec("scipy"):
                return
            cuts = []
            for cap, expected in [(0,2),(2,1),(None,1)]:
                items, plans, proof = discover(process,table,[(0,1),(1,0)],cap,cuts,
                                                max_rounds=8)
                self.assertEqual(len(items),expected)
                self.assertEqual([row[:2] for row in plans],[[0,1],[1,0]])
                self.assertTrue(all(row[3]>=0 for row in plans))
                self.assertEqual(len(cuts),1)
                self.assertTrue(proof)

