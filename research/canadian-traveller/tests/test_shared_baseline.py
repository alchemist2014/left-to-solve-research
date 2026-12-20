"""Counting common reports, with orientation and checks on the frozen plans."""
from hashlib import sha256
import unittest

from experiments.shared.model import Map
from experiments.shared.baseline import Union, summary, demand_order


def stamp(data):
    return sha256(data.encode("ascii")).hexdigest()


class Baseline(unittest.TestCase):
    def setUp(self):
        self.small=Map([(4,1,5,2),(0,3)], [(0,0),(0,1),(1,1)],
                        [3,2,5,4,1,2], (100,200,300))
        self.owner={v:(i,k) for i,ch in enumerate(self.small.chains)
                    for k,v in enumerate(ch)}

    def test_bidirectional(self):
        costs=Union(self.small,self.owner,7)
        costs.add([4,1,5,2], 2,stamp("4,1,5 2"))
        costs.add([1,4], 1,stamp("1,4"))
        costs.add([4,1], 1,stamp("4,1"))
        costs.add([3,0], 1,stamp("3,0"))
        total,dedup,regroup=costs.finish()
        self.assertEqual((total,len(dedup),len(regroup)),(5,4,3))
        self.assertEqual(self.small.ids(regroup,7),set(range(6)))

    def test_disconnected_marks(self):
        costs=Union(self.small,self.owner,5)
        costs.add([4],1,stamp("4"))
        costs.add([5],1,stamp("5"))
        self.assertEqual(costs.finish(),(2,[(0,0,1),(0,2,1)],[(0,0,3)]))

    def test_invalid(self):
        costs=Union(self.small,self.owner,0)
        for ids,n,digest in [([4,1],1,stamp("4 1")),([4,1],2,stamp("1 4")),
                             ([4,5],2,stamp("4 5")),([3,2,0],3,stamp("3 2 0"))]:
            with self.assertRaises(ValueError):
                costs.add(ids,n,digest)

    def test_aggregate(self):
        sites=self.small.sites
        counts={(s,t):int(s>t) for s in sites for t in sites if s!=t}
        pairs=demand_order(counts,sites)
        self.assertEqual(pairs[0],(200,100))
        self.assertEqual(len(pairs),6)
        journeys=[[s,t,100000,150000,[0]] for s,t in pairs]
        journeys[0][3:]=[-1,[]]
        m=summary(journeys,sites)
        self.assertEqual((m["feasible"],m["infeasible"],m["mean_ratio"],
                          m["mean_extra_km"],m["p95_ratio"]),(5,1,1.5,0.5,1.5))
        for broken in [journeys[1:],journeys+[journeys[0]],
                       [[200,100,100000,200001,[0]],*journeys[1:]],
                       [[200,100,100000,-1,[0]],*journeys[1:]]]:
            with self.assertRaises(ValueError):
                summary(broken,sites)
