"""Thresholds and negative cases for the nested policy."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import unittest
from ctp.chain import RATIO, inner_first, use_restart, navigate
from ctp.schedule import shift
from ctp.sim import World
from checks.chain import profiles, representative, phase_distribution, expected
from .test_chain import fixture, walk


class Fixed:
    def __init__(self,*args):
        self.it = iter(args)

    def getrandbits(self, width):
        j=next(self.it)
        assert 0 <= j < (1<<width)
        return j


class Limits(unittest.TestCase):
    def test_all_coin_outputs(self):
        self.assertEqual([inner_first(Fixed(i)) for i in range(256)],
                         [True]*177+[False]*79)
        self.assertEqual(sum(use_restart(Fixed(i)) for i in range(65536)),14371)

    def test_unchanged_prefix_before_pledge(self):
        before = "sa985 at1* ab235 bc242 ct1"
        after = " sz990 zt5"
        self.assertEqual(walk(before+after,[255]).length,2965)
        w=walk(before+after,[0])
        self.assertEqual(w.length,1463)
        other=walk(before+"*"+after,[0])
        self.assertEqual(w.log[:-1],other.log[:len(w.log)-1])
        self.assertEqual([x for x in w.notes if x[0]=="chain"],
                         [x for x in other.notes if x[0]=="chain"])

    def test_anchor_cutoff(self):
        rest=" sz990 zt5"
        self.assertEqual(walk("sa893 at1* ab246 bt1"+rest).length,1140)
        spec="sa893 at1* aw123 wb124 bt1"+rest
        self.assertEqual(walk(spec,[0]).length,1141)
        self.assertEqual(walk(spec,[255]).length,2781)

    def test_late_cutoff(self):
        spec="sa893 at1* ab124 bc124 ct1* cd239 de240 et1* sz990 zt5"
        self.assertEqual(walk(spec,[0]).length,3277)
        self.assertEqual(walk(spec.replace("bc124","bc125"),[0,255]).length,3279)
        self.assertEqual(walk(spec.replace("bc124","bc125"),[0,0]).length,4237)

    def test_rewinds_and_dead_ends(self):
        pre="sa893 at1* aw239 wc200 cx1* xt40 sy750 yr1* rt149 rx208 yb95 bv240 vt1*"
        next1=" vd239 de240 et1*"
        next2=" eu239 uj240 jt1*"
        all3=pre+next1+next2
        cases=[(pre,5829,3),(pre+next1,6787,4),(all3+" yk95 ki240 it5",4424,None),
               (pre+next1+" vk239 ki240 it5",5191,None),
               (all3.replace("vd239","vd208"),6725,None),
               (all3.replace("vd239","vd209"),7685,None),
               (all3.replace("yb95","yb8"),5655,None),
               (all3.replace("yb95","yb9"),7573,None)]
        for spec,length,dead in cases:
            with self.subTest(spec):
                w=walk(spec+" sz990 zt5",[0],order="syt")
                self.assertEqual(w.length,length)
                self.assertEqual([a[1] for a in w.notes if a[0]=="dead"],
                                 [] if dead is None else [dead])

    def test_grouped_shifts(self):
        for bits,d,opt in product((4,5,6),(1,3,6),(8,17)):
            total = Counter()
            for j in range(1<<bits):
                L=d*shift(j,bits,RATIO)
                word=[]
                while True:
                    value=representative(L)
                    self.assertLessEqual(value,L)
                    for f in (247,753,892,248,355,448,1000):
                        self.assertEqual(f*L//1000,f*value//1000)
                    word.append(value)
                    if L>=opt:
                        break
                    L*=RATIO
                total[tuple(word)]+=1
            self.assertEqual(dict(total),dict(profiles(bits,d,opt)))
        for d,opt in ((0,1),(5,2),(1,float("inf")),(1,float('nan')),(True,8),(1,True)):
            with self.assertRaises(ValueError):
                profiles(14,d,opt)

    def test_exact_mixture(self):
        g,s,t,f=fixture("sa999 at1* sb999 bt1")
        f=frozenset(f)
        eta=F(14371,65536)
        m=F(177,256)
        leaves=phase_distribution(g,s,t,f,1000,1000,1)
        self.assertEqual(sum(p*c for p,ok,c,_ in leaves),1000+1998*m)
        value,_=expected(g,s,t,f,1000,1000,1)
        # A last grid cell can also make the terminal itself a direct entry.
        count=sum(753*shift(j,14,RATIO)>=999 for j in range(16384))
        paid=m+(1-m)*F(count,16384)
        self.assertEqual(value,1000+1998*(eta+(1-eta)*paid))
        for first,outcome in [(0,2998),(14370,2998),(14371,1000),(65535,1000)]:
            w=World(g,s,t,f)
            navigate(g,s,t,w.attempt,k=1,bitsource=Fixed(first,0,177))
            self.assertEqual(w.length,outcome)

    def test_cuts_distribution(self):
        g,s,t,f=fixture("sa985 at1* ab239 bc240 ct1* cd239 de240 et1* sz990 zt5")
        dist=phase_distribution(g,s,t,frozenset(f),1000,995,3)
        self.assertEqual(sum(p*c for p,ok,c,_ in dist),F(133868159,32768))
        self.assertEqual(len(dist),3)
