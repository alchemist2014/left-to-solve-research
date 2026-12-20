"""Adversarial traces for two nested trials."""
from fractions import Fraction as F
from itertools import product
import unittest
from ctp.graph import Graph
from ctp.chain import ChainTraveller, navigate, RATIO, grid_bits
from ctp.schedule import shift
from ctp.sim import World, audit, replay, simulate


class Tape:
    def __init__(self, draws=()):
        self.draws = iter(draws)
        self.taken = 0

    def getrandbits(self, width):
        assert width == 8
        self.taken += 1
        return next(self.draws)


def fixture(spec, order="st"):
    letters = list(order)
    links, closed = [],set()
    for token in spec.split():
        u,v = token[:2]
        for x in u,v:
            if x not in letters:
                letters.append(x)
        if token.endswith("*"):
            closed.add(len(links))
        links.append((letters.index(u),letters.index(v),int(token[2:].strip("*"))))
    return Graph(len(letters),links),letters.index("s"),letters.index("t"),closed


def walk(spec, draws=(), cap=1000, order="st", success=True, initial=()):
    g,s,t,f = fixture(spec,order)
    tape = Tape(draws)
    w = World(g,s,t,f)
    nav = ChainTraveller(g,s,t,w.attempt,bitsource=tape,notes=w.notes)
    nav.known.update(initial)
    if nav.phase(cap) != success or tape.taken != len(draws):
        raise AssertionError(w.notes)
    if success:
        assert audit(g,s,t,f,w.log)==w.length
    else:
        assert w.position==s
    return w


class Chain(unittest.TestCase):
    rest = " sz990 zt5"

    def test_late_bridge(self):
        spec = "sa985 at1* ab235 bc242 ct1*" + self.rest
        for d in range(256):
            w = walk(spec,[d])
            self.assertEqual(w.length,3919 if d<177 else 2965)
            self.assertEqual([a.edge for a in w.log if not a.open], [1,4] if d<177 else [1])
            self.assertIn(("chain",1,(4,),d<177),w.notes)

    def test_nested_pledge(self):
        spec = "sa985 at1* ab239 bc240 ct1* cd239 de240 et1*" + self.rest
        for extra in ("", " eu239 uv240 vt1*"):
            self.assertEqual(walk(spec+extra,[177]).length,2965)
            inner = walk(spec+extra,[176,176])
            self.assertIn(("chain",1,(),True),inner.notes)
            self.assertEqual(inner.length,2965+958*(3 if extra else 2))
            self.assertEqual(walk(spec+extra,[176,177]).length,2965+958)
            self.assertEqual([a[1] for a in inner.notes if a[0]=="blocked"],
                             ["primary","chain-1","chain-2"]+ (["forced"] if extra else []))

    def test_new_gate_local_retry(self):
        spec = "sa893 at1* aw239 wc200 cg1 gt1* gb20 bt5" + self.rest
        inner = walk(spec,[0])
        self.assertEqual(inner.length,1358)
        self.assertEqual(walk(spec,[255]).length,2781)
        self.assertIn(("gate",4,5),inner.notes)

    def test_full_chain_pushed_before_failure(self):
        spec = "sa893 at1* aw239 wc200* cx1* xg35 gt5 gb20 bt5 sc930 sx920"+self.rest
        inner = walk(spec,[0])
        self.assertEqual(inner.length,5084)
        self.assertIn(("chain",1,(4,5),True),inner.notes)
        self.assertEqual(walk(spec,[255]).length,2781)

    def test_fourth_prefix_trial(self):
        spec = ("sa893 at1* aw239 wc200 cx1* xt40 sy750 yr1* rt149 rx208 "
                "yb95 bv240 vt1* vd239 de240 et1* eu239 uj240 jt1*"+self.rest)
        inner = walk(spec,[0],order="syt")
        self.assertEqual(inner.length,7745)
        self.assertEqual([a[1] for a in inner.notes if a[0]=="blocked"],
                         ["primary","chain-1","prefix","prefix-2","prefix-3","prefix-4"])
        self.assertEqual(walk(spec,[255],order="syt").length,4951)

    def test_unmarked_bridge_from_prefix(self):
        spec = ("sa893 at1* aw239 wc200 cx1* xg35 gt5* sy750 yr1* rt149 rx208 "
                "sx960 yb40 bg120*"+self.rest)
        a = walk(spec,[0],order="syt")
        self.assertEqual(a.length,7229)
        self.assertIn(("primary-bridge",6),a.notes)
        self.assertEqual(walk(spec,[255],order="syt").length,4361)

    def test_positive_conditional_excess(self):
        spec = ("sa893 at1* aw239 wc200 cx1* xg35 gt5* sx960 gb239 bv95 vt150* "
                "sv750"+self.rest)
        costs = [walk(spec,d).length for d in ([0,0],[0,255],[255])]
        self.assertEqual(costs,[6317,7149,4949])
        m=F(177,256)
        self.assertEqual(m*(m*costs[0]+(1-m)*costs[1])+(1-m)*costs[2],
                         F('6072.3623046875'))

    def test_empty_source_and_one_sided(self):
        self.assertEqual(walk("sa800 at100").length,900)
        self.assertEqual(walk("sa1 at1").length,2)
        w = walk("sa1 at1* st3")
        self.assertEqual(w.length,5)
        self.assertIn(("entry",0),w.notes)
        self.assertIn(("blocked","primary",1,2),w.notes)
        self.assertEqual(walk("sa1 at1",cap=1,success=False).log,[])
        self.assertEqual(walk("sa900 at1* st1001",success=False).length,1800)
        self.assertEqual(walk("sa900 at1* st1001",cap=1001,initial={1}).length,1001)

    def test_two_boundaries(self):
        spec = "sb800 sy800 sx800 sc800 bv10 xw10 yv10 vt120 ct10* wt20* wv220*"
        for d,cost,failed in ((176,2550,[9,10]),(177,4150,[9,10,8])):
            w=walk(spec,[177,176,d])
            self.assertEqual(w.length,cost)
            self.assertEqual([a for a in w.notes if a[0]=="split"],
                             [("split",4,False),("split",5,True),("split",7,d==176)])
            self.assertEqual([a.edge for a in w.log if not a.open],failed)
        g,s,t,f = fixture(spec)
        for d in product((176,177),repeat=5):
            w = World(g,s,t,f)
            tr = ChainTraveller(g,s,t,w.attempt,bitsource=Tape(d),notes=w.notes)
            self.assertTrue(tr.phase(1000))
            self.assertEqual(audit(g,s,t,f,w.log),w.length)
            self.assertLessEqual(w.length,930+6000)

    def test_old_gate_on_prefix_trials(self):
        start="sa893 al1* aw239 wc200 cx1* xl40 sy750 yr1* rl149 rx207 "
        end=" lh1 ht1* hf1 ft2 sz990 zt5"
        for i,detour in enumerate(("yb95 bv240 vl1","yb95 bv240 vl1* vd239 de240 el1",
                                  "yb95 bv240 vl1* vd239 de240 el1* eu239 uj240 jl1")):
            w=walk(start+detour+end,[176,176],order="syt")
            self.assertEqual(w.length,3754+479*i)
            self.assertTrue(any(a[0]=="retry" for a in w.notes))

    def test_shortened_approach(self):
        w=walk("sa893 at1* aw239 wc20* cx1* xg20 gt160 gb120 bt50 sx750"+self.rest,[176])
        self.assertEqual(w.length,3194)
        self.assertEqual([a.edge for a in w.log if not a.open],[1,3])
        self.assertEqual([a.edge for a in w.log[-3:]],[9,5,6])

    def test_rational_scale_and_replay(self):
        g,s,t,f = fixture("sa985 at1* ab235 bc242 ct1*"+self.rest)
        for seed in range(50):
            for k in (None,2,7):
                w = simulate(g,s,t,f,seed,strategy=navigate,k=k)
                replay(g,s,t,w.log,seed,strategy=navigate,k=k)
                self.assertEqual(audit(g,s,t,f,w.log),w.length)
                self.assertGreaterEqual(w.length,995)
        for a in (F(1,31),2**1200):
            g=Graph(3,[(0,1,3*a),(1,2,a),(0,2,10*a)])
            w=simulate(g,0,2,{1},15,strategy=navigate,k=1)
            self.assertEqual(w.length,16*a*g.scale)
        g=Graph(2,[(0,1,5)])
        self.assertEqual(simulate(g,0,0,{0},0,strategy=navigate).log,[])
        self.assertEqual(simulate(g,0,1,{},0,strategy=navigate,k=0).length,5)
        with self.assertRaises(ValueError):
            simulate(g,0,1,{0},0,strategy=navigate)

    def test_long_line(self):
        n=6000
        g=Graph(n,[(i,i+1,1) for i in range(n-1)])
        w=World(g,0,n-1,set())
        self.assertTrue(ChainTraveller(g,0,n-1,w.attempt,bitsource=Tape()).phase(n))
        self.assertEqual(w.length,n-1)

    def test_shift_bounds(self):
        g=Graph(5,[(0,4,1),(1,2,2)])
        for k in (1,2,None):
            m=1<<grid_bits(g,k)
            self.assertGreaterEqual(m,16384*(k or 2))
            self.assertLess(shift(m-1,m.bit_length()-1,RATIO),RATIO)
        for j in range(32):
            self.assertTrue(RATIO**j <= shift(j,5,RATIO)**32 <= RATIO**j*F(1025,1024)**64)


if __name__ == "__main__":
    unittest.main()
