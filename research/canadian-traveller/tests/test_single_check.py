"""Negative controls for the exact distribution check, including physical ties."""
from dataclasses import replace
from fractions import Fraction
import subprocess
import sys
import unittest

from checks.single import verify, table, stems, coins
from ctp.single import build


class SingleCheck(unittest.TestCase):
    def test_optimized_import_stops(self):
        code = "from checks.single import verify\nverify(None,None,None,None,None)"
        result = subprocess.run([sys.executable,"-O","-c",code],capture_output=True,text=True)
        self.assertNotEqual(result.returncode,0)
        self.assertIn("verification requires assertions",result.stderr.lower())

    @unittest.skipUnless(__debug__,"verification requires assertions")
    def test_alternating_shared_stem(self):
        for m in (3,6,10):
            g,s,t = stems(m)
            p = build(g,s,t)
            count = verify(g,s,t,p,table(g))
            self.assertEqual(len(p.groups),m)
            self.assertEqual([a.delta for a in p.groups],
                             [Fraction(i,2*m) for i in range(1,m+1)])
            self.assertTrue(all(p.counts))
            self.assertGreaterEqual(count["shared"],1)
            self.assertGreater(count["worlds"],m)
            self.assertGreater(count["walks"],count["worlds"])

    @unittest.skipUnless(__debug__,"verification requires assertions")
    def test_incorrect_distribution(self):
        g,s,t = coins(7)
        p = build(g,s,t)
        self.assertEqual(len(p.paths),2)
        info = table(g)
        verify(g,s,t,p,info)
        for bad in (replace(p,counts=(1,0),bits=0),replace(p,counts=(0,1),bits=0),
                    replace(p,counts=(1,1),bits=2),replace(p,x=p.x+1),
                    replace(p,paths=(p.paths[0],p.paths[0])),
                    replace(p,paths=(p.paths[0],tuple(reversed(p.paths[1]))))):
            with self.assertRaises(AssertionError):
                verify(g,s,t,bad,info)
