"""Histories involving several different closure responses on the same trip."""

from tests.test_selective import (
    INNER,
    ON,
    OUTER,
    SPLIT_IN,
    SPLIT_OUT,
    Walk,
    edges,
    notes,
)

SPILL = "sx820 sa750 sy750 sd720 su740 st990 xt30* xa200* ab10 bd20* by72 yd68 df30 df31 fe8 et110* eu140 ut160"
REVERSE = "sa642 ag4* at232 gu225 ut5 xu4 bx4* sx950 sb983 ut6 bz100 zg232"
SETTLE = "sa610 at245 ar4* rt245 tl170 ly5* sl825 sy820 yu50 ur150 sx810 xt30* xl220*"
LIMIT = "sx805 xt25* xa190 aw175 wg1 gr40* rt4* gy220 yt10* sy980 sp740 pw5 sr930 st1060 sa750"


class RareTrips(Walk):
    def test_exterior_length_increase_makes_witness_backup_necessary(self):
        spec = "sP779 Pt30* Pb200* sb780 bx100 bx101 xG4 GY6 Yu3* Gu10 ut73 sY734 xr1* rz171 zv1 vx174 zy1 sz742 sy740"
        w = self.play(spec, [ON, INNER, SPLIT_IN, SPLIT_OUT], 4371)
        self.assertEqual(
            edges(w), [0, 1, 2, 0, 11, 8, 11, 18, 16, 13, 12, 13, 14, 15, 6, 9, 10]
        )
        self.assertEqual(notes(w, "backup"), [("backup", 9, "ordinary")])
        self.assertEqual(notes(w, "push")[-1][3:5], (86, 175))
        self.assertFalse(notes(w, "retry"))

    def test_affordable_chain_failure_spills_once_into_a_later_block(self):
        w = self.play(SPILL, [ON, INNER], 2878)
        self.assertEqual(edges(w), [0, 6, 7, 0, 1, 8, 9, 10, 11, 12, 14, 15, 16, 17])
        self.assertEqual(notes(w, "spill"), [("spill", 15, "chain")])
        self.assertEqual(notes(w, "blocked")[-1][1:3], ("alternative", 15))

    def test_reverse_trial_only_strictly_above_the_threshold(self):
        tape = [ON, SPLIT_IN, SPLIT_IN, SPLIT_OUT]
        w = self.play(REVERSE, tape, 1545)
        self.assertEqual(edges(w), [8, 6, 10, 11, 1, 3, 4])
        self.assertEqual(notes(w, "response"), [("response", "ordinary", True, 332)])
        self.assertEqual(notes(w, "target"), [("target", 1, (3, 4))])
        w = self.play(REVERSE.replace("zg232", "zg231"), tape, 3587)
        self.assertEqual(edges(w), [8, 6, 10, 11, 1, 11, 10, 8, 7, 5, 4])
        self.assertEqual(notes(w, "response"), [("response", "ordinary", True, 331)])
        self.assertFalse(notes(w, "target"))

    def test_reverse_change_in_a_chain_uses_no_response_draw(self):
        w = self.play(SETTLE, [ON, INNER, SPLIT_IN, SPLIT_OUT], 4655)
        self.assertEqual(edges(w), [10, 11, 12, 10, 7, 5, 8, 9, 2, 9, 8, 7, 6, 4])
        self.assertEqual(notes(w, "response"), [("response", "chain", True, 200)])
        self.assertFalse(notes(w, "chain-test"))
        self.assertFalse(notes(w, "target"))

    def test_old_outer_order_restricts_the_return_at_a_later_boundary(self):
        # The walk reaches g from y, before f=wg. The fresh price of w is
        # 745 > 739, so the saved limit of 217 controls this particular step.
        w = self.play(LIMIT, [ON, OUTER], 5430, arrived=False)
        self.assertEqual(edges(w), [0, 1, 0, 12, 6, 5, 12, 9, 8, 9])
        self.assertIn(("limit", 4, 217), notes(w, "limit"))
        self.assertFalse(notes(w, "shortcut"))
        w = self.play(LIMIT.replace("gy220", "gy217"), [ON, OUTER], 5413, arrived=False)
        self.assertIn(("limit", 4, 217), notes(w, "limit"))
        self.assertEqual(notes(w, "shortcut"), [("shortcut", (7, 4, 11, 10))])
        self.assertEqual(edges(w)[-4:], [7, 4, 11, 10])
