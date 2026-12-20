from collections import Counter
import subprocess
import sys
import unittest

from checks.oriented_cases import CASES, run_part


class Stress(unittest.TestCase):
    def test_optimized_python(self):
        for call in ("run_part(('validation',0,1))","run()"):
            process=subprocess.run([sys.executable,"-B","-O","-c",
                                    "from checks.oriented_cases import run, run_part\n"+call],
                                   capture_output=True,text=True,timeout=4)
            self.assertNotEqual(process.returncode,0)
            self.assertIn("assertions required",process.stderr)

    def test_rare_events(self):
        for name,event in (("validation","blocked_validation"),("turn","blocked_reverse"),
                           ("turn","search_1"),("two_marks","search_2"),
                           ("outer","paired"),("long_validation","retrace")):
            with self.subTest(name=name,event=event):
                totals=Counter()
                for i in range(3):
                    row,worst,_=run_part((name,i,3))
                    self.assertLessEqual(worst,1)
                    totals.update(row)
                self.assertEqual(totals["assignments"],1<<len(CASES[name][2]))
                self.assertGreater(totals[event],0)
                self.assertEqual(totals["walks"],totals["endpoint_replays"])
