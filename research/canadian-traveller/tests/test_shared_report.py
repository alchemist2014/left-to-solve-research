"""Minimum claims must match witnesses, full panels and input digests."""
from copy import deepcopy
import unittest

from experiments.shared.report import combine, RULES


class Join(unittest.TestCase):
    def sample(self):
        panels={"none":dict(rule="none",counts={"reports":0,"trips":3660,"failed":10})}
        proofs={}
        prices={}
        for j,rule in enumerate(RULES):
            row=prices[rule]=dict(total=12,dedup=11,regroup=10)
            for mode in ("dedup","regroup","plan"):
                label=rule+"-"+mode
                counts=dict(reports=row.get(mode,8-j),trips=3660,failed=0)
                panels[label]=dict(rule=rule,counts=counts)
            proofs[rule]={"lower":8-j}
        info={"index":"abc"}
        return dict(index=info,panels=panels),dict(index=info.copy(),proofs=proofs),dict(index="abc",prices=prices)

    def test_receipts(self):
        v,p,c=self.sample()
        got=combine(v,p,c)
        self.assertEqual(got["optima"],dict(zip(RULES,(8,7,6,5,4))))
        for field,value in (("failed",1),("trips",3659),("reports",6)):
            changed=deepcopy(v)
            changed["panels"]["100m-plan"]["counts"][field]=value
            with self.assertRaises(ValueError):
                combine(changed,p,c)
        p["proofs"]["100m"]["lower"]=8
        with self.assertRaises(ValueError):
            combine(v,p,c)

    def test_wrong_scope(self):
        v,p,c=self.sample()
        p["index"]["index"]="other"
        with self.assertRaises(ValueError):
            combine(v,p,c)
        p["index"]["index"]="abc"
        c["prices"]["full"]["regroup"]=9
        with self.assertRaises(ValueError):
            combine(v,p,c)
        c["prices"]["full"]["regroup"]=10
        del v["panels"]["250m-plan"]
        with self.assertRaises(ValueError):
            combine(v,p,c)
