"""Separate calculations for all-shift enumeration and raw endpoint prices."""
from collections import Counter
from fractions import Fraction as F
import subprocess
import sys
import unittest

from checks.exhaustive import distances
from checks.oriented import (bounds, endpoints, factor, floors, phase, profiles,
                             sequence, terminal, verify, word)
from tests.test_chain import fixture
from tests.test_oriented import (FAILED, GATE, INTACT, MOVING, UNRELATED, SKIP,
                                 SHORTCUT, STRICT, AGAIN)


def inputs(spec, order="st"):
    g, s, t, f = fixture(spec, order)
    opt = distances(g.n, g.edges, f)[0][s][t]
    d = distances(g.n, g.edges, ())[0][s][t]
    return g, s, t, frozenset(f), d, opt


class Ranges(unittest.TestCase):
    def test_all_floors(self):
        self.assertEqual(floors(F(1000)), (1000,750,250,833,888,972,666,729,83,500,916))
        self.assertEqual(floors(F(1000)), floors(1000+F(1,64)))
        self.assertNotEqual(floors(F(1000)), floors(1000-F(1,2**100)))
        a = F(48,35)
        self.assertNotEqual(floors(a), floors(a-F(1,10**4)))

    def test_independent_root_inequalities(self):
        scale = 1 << 58
        for index in (0, 1, 1234, 15775022, 60694626, 339650534, 2**29-1):
            answer = factor(index,29)
            w = scale
            for j in range(29):
                a,b = (4,3) if index>>j & 1 else (1,1)
                low,high = scale-1,2*scale
                while high-low>1:
                    mid=(low+high)//2
                    if mid**2*b >= a*scale*w:
                        high=mid
                    else:
                        low=mid
                w=high
            self.assertEqual(answer, F(w,scale))
            self.assertTrue(1<=answer<F(4,3))

    def test_partition_vs_all_shifts(self):
        for d,opt in ((1,1),(7,9),(9,11),(7,300),(100,121)):
            words = [word(d,opt,i,8) for i in range(256)]
            pairs = profiles(d,opt,8)
            self.assertEqual([i for l,h in pairs for i in range(l,h+1)], list(range(256)))
            for l,h in pairs:
                self.assertTrue(all(words[i]==words[l] for i in range(l,h+1)))
                if h<255:
                    self.assertNotEqual(words[h],words[h+1])
        for args in ((0,1,8), (2,1,8), (1,1,3), (1,1,30), (1,1,True)):
            with self.assertRaises(ValueError):
                profiles(*args)

    def test_raw_price_and_small_public_cases(self):
        v, L, D = F(900), F(1200), 1000
        c=F(699051,1<<20)
        beta=F(223023,1<<18)
        tau=F(57143,100000)
        for pair, enabled, disabled in (
                ((950,970), c*1200, c*1200),
                ((830,970), 865, 900),
                ((876,920), 900, 900),
                ((853,881), 867*(1-tau)+tau*900, 881*(1-tau)+tau*900),
                ((877,881), 881*(1-tau)+tau*900, 881*(1-tau)+tau*900)):
            result=sequence(L,D,{0:pair},False)
            self.assertEqual(result, L+2*(beta*enabled+(1-beta)*disabled))
        small = {1:(150,880)}
        self.assertEqual(sequence(L,D,small,False),L+2*(beta*F(35,36)*L-(3*beta/2-1)*150))
        b = F(183501,1<<18)
        self.assertEqual(sequence(L,D,small,True),L+2*(b*v*F(71,72)+(1-b)*b*F(35,36)*L))
        self.assertEqual(terminal(L,D,small,{1},False),L)
        self.assertEqual(terminal(L,D,small,set(),True),L+2*(b*F(35,36)*L-(3*b/2-1)*150))

    def test_moving_choice(self):
        g,s,t,f,d,opt = inputs(MOVING)
        expected=[]
        # Stand-in future costs for the next phase, conditional on exhaustion.
        def future(known):
            self.assertEqual(known,f)
            return (F(11),F(11))
        for i in range(6):
            cap=F(9)+F(i,128)
            r=F(((1<<22)*(16/cap-1))//1,1<<22)
            expected.append(11+16*r*F(349525,1<<20))
            result=phase(g,s,t,f,opt,frozenset(),cap,cap,Counter(),False,future,True)
            self.assertEqual(result,(expected[-1],)*2)
        lo,hi=F(9),F(9)+F(5,128)
        result=phase(g,s,t,f,opt,frozenset(),lo,hi,Counter(),False,future,True)
        self.assertEqual(result,(min(expected),max(expected)))

    def test_new_force_branch_inside_interval(self):
        g,s,t,f,d,opt=inputs(SKIP.replace("sg750","sg899"))
        lo,hi=F(1000),F(16001,16)
        batch=Counter()
        a,b=phase(g,s,t,f,opt,frozenset(),lo,hi,batch,False)
        counts=[]
        for i in range(9):
            cap=lo+F(i,128)
            stats=Counter()
            x,y=phase(g,s,t,f,opt,frozenset(),cap,cap,stats,False)
            self.assertTrue(a<=x==y<=b)
            counts.append(stats["walks"])
        self.assertLess(counts[0],counts[1])
        self.assertEqual(batch["walks"],counts[-1])

    def test_small_direct_grid(self):
        g,s,t,f,d,opt=inputs(MOVING)
        low,high,stats=verify(g,s,t,f,d,opt,None,bits=8,replay=True)
        values=[]
        for i in range(256):
            cap=d*factor(i,8)
            p=F(((1<<22)*(16/cap-1))//1,1<<22)
            if 8<=F(436907,524288)*cap:
                values.append(11)
            else:
                values.append(11+16*p*F(349525,1<<20))
        eta=F(37361,1<<18)
        actual=eta*27+(1-eta)*sum(values)/256
        self.assertTrue(low<=actual<=high)
        self.assertEqual(stats["grid_indices"],256)
        self.assertGreater(stats["varying_nodes"],0)

    def test_fixed_caps_and_mixed_journeys(self):
        for spec,cap,order in ((AGAIN,1000,"st"),(STRICT,1000,"syt"),(FAILED,1000,"st"),
                               (GATE,10000,"st"),(INTACT,10000,"st"),(UNRELATED,1000,"st"),
                               (SHORTCUT,1000,"st")):
            g,s,t,f,d,opt=inputs(spec,order)
            for public in (False,True):
                stats=Counter()
                a,b=phase(g,s,t,f,opt,frozenset(),F(cap),F(cap),stats,public,replay=True)
                self.assertTrue(opt<=a==b<=terminal(F(cap),opt,endpoints(g,s,f),set(),public))
                self.assertEqual(stats["walks"],stats["endpoint_replays"])
        for spec in (MOVING,"sa8 at1* sb9 bt1* sc9 ct1","sa1 at1* st9 bb1*",
                     "sa9 at1* sb9 bt1","st1 ss3* xx4*","st1"):
            g,s,t,f,d,opt=inputs(spec)
            for k in (None,len(f),len(f)+1):
                lo,hi,stats=verify(g,s,t,f,d,opt,k,replay=True)
                self.assertTrue(opt<=lo<=hi<=bounds(len(f),k)*opt)
                self.assertEqual(stats["grid_indices"],0 if k==0 else 1<<29)
        with self.assertRaises(ValueError):
            verify(*inputs(MOVING),0)

    def test_refuse_optimized_python(self):
        r=subprocess.run([sys.executable,"-B","-O","-m","checks.oriented"],
                         capture_output=True,text=True,timeout=4)
        self.assertIn("assertions required",r.stderr)
        self.assertNotEqual(r.returncode,0)
