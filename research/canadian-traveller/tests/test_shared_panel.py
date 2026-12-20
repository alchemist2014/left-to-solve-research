"""Checking a restricted plan against missing route choices on a larger panel."""
import importlib.util
import unittest

from experiments.shared.model import Map
from experiments.shared.panel import panel, separate, recover, catalogue


class Example:
    lengths={(0,1):10,(0,2):8,(1,2):5,(1,0):10,(2,0):8,(2,1):5}

    def __init__(self):
        self.visits=[]
        self.reverse=False

    def run(self,command,pairs,paid):
        if command!="F":
            raise ValueError("unexpected request")
        self.visits.extend(pairs)
        out=[]
        for i in pairs:
            d=self.lengths[i]
            if i==(0,1):
                out.append([d,d,[3]] if 0 in paid else [d,-1,[]])
            elif i==(0,2):
                out.append([d,d,[2]] if 1 in paid else [d,d+2,[3,1]]
                           if 0 in paid else [d,-1,[]])
            elif i==(1,2):
                out.append([d,d,[4]] if 2 in paid else [d,-1,[]])
            else:
                out.append([d,d,[5]])
        return out

    def events(self,paths):
        return [[[int(self.reverse),1]] if path==[3,1] else [[1,1]] for s,t,path in paths]


class Panel(unittest.TestCase):
    def setUp(self):
        self.data=Map([(0,),(1,),(2,)],[(0,0),(1,0),(2,0)],[20,6,7],(0,1,2))
        self.book={(0,1):[((0,1),)], (0,2):[((1,1),)], (1,2):[((2,1),)]}
        self.pool=Example()

    def test_full_replay(self):
        with self.assertRaises(ValueError):
            panel(self.pool,self.data,0,[(0,0,1)])
        result=panel(self.pool,self.data,0,[(0,0,1),(2,0,1)])
        self.assertEqual(len(result["trips"]),6)
        self.assertEqual(result["trips"][1],[0,2,8,10,[3,1]])
        self.assertEqual(result["reports"],[(0,0,1),(2,0,1)])

    def test_update_routes(self):
        step=separate(self.pool,self.data,0,[(0,0,1)],self.book)
        self.assertEqual(step,[(1,2)])
        self.assertEqual(self.pool.visits,[(0,2),(1,2)])
        self.assertIn(((0,1),),self.book[0,2])

    @unittest.skipUnless(importlib.util.find_spec("scipy"), "discovery uses scipy")
    def test_restrict(self):
        plan,active=recover(self.pool,self.data,0,self.book,{(0,1)})
        self.assertEqual(set(plan),{(0,0,1),(2,0,1)})
        self.assertEqual(active,{(0,1),(1,2)})
        wrong=[(0,1,[3]),(1,0,[5])]
        with self.assertRaises(ValueError):
            catalogue(self.pool,wrong,set(self.book))

    def test_reversal(self):
        g=Map([(0,1),(2,)],[(0,0),(0,1),(1,0)],[20,6,7],(0,1,2))
        book={(0,1):[((1,1),)],(0,2):[((0,1),)]}
        self.pool.reverse=True
        self.assertFalse(separate(self.pool,g,0,[(0,0,1)],book))
        self.assertEqual(self.pool.visits,[(0,2)])
