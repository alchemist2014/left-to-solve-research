"""Independent log enclosure and numerical certificate regressions."""
from fractions import Fraction as F
import unittest

from checks.oriented_bounds import certificate, log_bounds, margins
from ctp import oriented


class Constants(unittest.TestCase):
    def test_both_log_enclosures(self):
        for i in range(35):
            u=F(i,102)
            lo,hi=log_bounds(1+u)
            alt=sum((-1)**(j+1)*u**j/j for j in range(1,61))
            self.assertTrue(lo<=alt<=alt+u**61/61<=hi)
            self.assertLess(hi-lo,F(1,10**21))

    def test_numerical_endpoints(self):
        self.assertTrue(all(isinstance(x, F) and x>0 for x in margins().values()))
        self.assertTrue(all(isinstance(x, F) for x in log_bounds(1)))
        result=certificate()
        self.assertEqual(result["private"]["maximum"],"1.643594856935")
        self.assertEqual(result["private"]["additive"],"1.136070356627")
        self.assertEqual(result["public"]["maximum"],"1.653206303288")
        self.assertEqual(result["reserved"]["maximum"],"1.653205242277")

    def test_intended_draw_counts(self):
        self.assertEqual((oriented.GRID_BITS,oriented.POLICY_BITS), (29,18))
        self.assertEqual((oriented.RESTART_COUNT,oriented.ENABLE_COUNT), (37361,223023))
        self.assertEqual((oriented.PUBLIC_RESTART,oriented.PUBLIC_ENABLE), (56259,183501))
        self.assertEqual((oriented.SPLIT_COUNT,oriented.CHAIN_COUNT,oriented.ORDER_COUNT),
                         (599186,466034,699051))
        self.assertEqual((oriented.Z,oriented.ALPHA), (F(35,36),F(5,12)))
