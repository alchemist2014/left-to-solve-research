from collections import Counter
import unittest
import subprocess
import sys
from checks.ordered_cases import CASES, run_part


class OrderCases(unittest.TestCase):
    def test_optimization_disables_certification(self):
        for call in ("run_part(('late',0,1))", "run()"):
            out=subprocess.run([sys.executable,"-O","-c",
                                "from checks.ordered_cases import run_part, run\n"+call],
                               capture_output=True,text=True)
            self.assertNotEqual(out.returncode,0)
            self.assertIn("assertions required",out.stderr)

    def test_required_decisions(self):
        for name, event in (("strict", "blocked_prefix-4"), ("deep","chain_6"),
                            ("tie","blocked_prefix-3"), ("new_decision","chain_2")):
            total=Counter()
            for i in range(3):
                seen,_,_=run_part((name,i,3))
                total.update(seen)
            self.assertEqual(total["assignments"],1<<len(CASES[name][2]))
            self.assertGreater(total[event],0)
            self.assertGreater(total["walks"],total["phases"])
            self.assertGreater(total["terminal"],0)
