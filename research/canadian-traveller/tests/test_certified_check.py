import unittest

from checks.certified import sweep
from ctp.certified import MODES


class Sweep(unittest.TestCase):
    def test_probes_closures_and_unreachable_suffix(self):
        edges = [(0,1,1),(0,2,500000),(1,2,1)]
        counts = sweep(3,edges,[(1,0)]*3)
        self.assertEqual(counts["physical_worlds"],8)
        self.assertEqual(counts["local_stranded"],1)
        self.assertEqual(counts["journeys"],len(MODES)*counts["feasible_pairs"])
        self.assertGreater(counts["online_world_checks"],counts["feasible_pairs"])
        self.assertGreater(counts["queries"],0)

    def test_lower_check_scores(self):
        edges = [(0,1,1),(0,2,500000),(1,2,1)]
        result = sweep(3,edges,[(1,0)]*3,fewer=True)
        self.assertEqual(result["physical_worlds"],8)
        self.assertNotIn("local_stranded",result)
        self.assertEqual(result["guaranteed_journeys"],7*result["feasible_pairs"])
        self.assertEqual(result["journeys"],result["guaranteed_journeys"])
        self.assertGreater(result["online_world_checks"],result["feasible_pairs"])
        self.assertGreater(result["queries"],0)
        self.assertIn("scale16_zero_checks",result)
        self.assertNotIn("cautious_over_optimum",result)

    def test_empty(self):
        result = sweep(2,[],[])
        self.assertEqual(result["journeys"],0)
        self.assertEqual(result["graphs"],1)
