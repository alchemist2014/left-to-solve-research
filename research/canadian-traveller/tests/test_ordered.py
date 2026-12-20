"""Regression tests for the distance cap procedure with stored gate prices."""
from fractions import Fraction as F
from itertools import product
import unittest
from unittest.mock import patch

from ctp.graph import Graph
from ctp.ordered import OrderedTraveller, Reservations, navigate
from ctp.sim import World, audit, replay, simulate
from tests.test_chain import fixture

FULL = 1 << 22
M = 1 << 20
INNER = (20, 699050)
OUTER = (20, 699051)
RESTART = (22, 1168606)
PHASE = (22, 1168607)
END = " sz990 zt5"
LATE = "sa985 at1* ab235 bc242 ct1*" + END
AGAIN = ("sa985 at1* ab239 bc240 bc240 ct1* cd239 de240 de240 et1* "
         "eu239 uv240 vt1*" + END)
STRICT = ("sa893 at1* aw239 wc200 cx1* xt40 sy747 yr1* rt149 rx211 "
          "yb95 bv240 vt1* vd199 de200 et1* eu145 uj144 jt1*" + END)
SKIP = ("sa844 at1* aw239 wc100* cx1 xg35 gh100 ht1* gb125 bd245 dt1 "
        "sc850 sg750" + END)


class Tape:
    def __init__(self, draws):
        self.draws = list(draws)

    def getrandbits(self, width):
        if not self.draws:
            raise AssertionError(("unplanned draw", width))
        expect, value = self.draws.pop(0)
        if width != expect or not 0 <= value < (1 << width):
            raise AssertionError((width, expect, value))
        return value


def play(spec, draws=(), cap=1000, order="st", *, ok=True, known=()):
    g, s, t, failed = fixture(spec, order)
    w = World(g, s, t, failed)
    tape = Tape(draws)
    tr = OrderedTraveller(g, s, t, w.attempt, bitsource=tape, notes=w.notes)
    tr.known.update(known)
    if tr.phase(cap) != ok or tape.draws:
        raise AssertionError((w.log, w.notes, tape.draws))
    if ok:
        assert audit(g, s, t, failed, w.log) == w.length
    else:
        assert w.position == s
    return w


def failures(w):
    return [a.edge for a in w.log if not a.open]


class Orders(unittest.TestCase):
    def test_all_bridges_and_first_choice(self):
        force = play(LATE, [(22, 4068474)])
        inner = play(LATE, [(22, 4068473), INNER])
        outer = play(LATE, [(22, 4068473), OUTER])
        self.assertEqual([w.length for w in (force, inner, outer)], [3919, 3919, 2965])
        self.assertEqual([failures(w) for w in (force, inner, outer)], [[1,4],[1,4],[1]])
        self.assertEqual(force.log, inner.log)
        self.assertIn(("gap", F(3,200), 4068474), inner.notes)
        self.assertIn(("chain", 1, (3,4), True), inner.notes)
        self.assertIn(("chain", 1, (3,4), False), outer.notes)
        self.assertFalse(any(n[0] == "chain" for n in force.notes))
        clear = LATE.replace("ct1*", "ct1")
        outer_open = play(clear, [(22, 4068473), OUTER])
        self.assertEqual(outer.log, outer_open.log)
        self.assertEqual(outer.notes, outer_open.notes)
        win = play(clear, [(22, 0), INNER])
        self.assertEqual(win.length, 1463)
        self.assertEqual(win.log[:-1], inner.log[:len(win.log)-1])

    def test_repeated_orders_and_forcing(self):
        for i in range(3):
            w = play(AGAIN, [(22, 0)] + [INNER]*i + [OUTER])
            self.assertEqual(w.length, 2965+958*i)
            self.assertEqual(failures(w), [1,5,9][:i+1])
        all_inner = play(AGAIN, [(22,0)] + [INNER]*3)
        self.assertEqual(all_inner.length, 5839)
        self.assertEqual(failures(all_inner), [1,5,9,12])
        self.assertEqual([n[2] for n in all_inner.notes if n[0]=="chain"][:2], [(),()])
        forced = play(AGAIN, [(22, FULL-1)])
        self.assertEqual(forced.length, 4881)
        self.assertEqual(failures(forced), [1,5,9])

    def test_positive_potential_after_a_repeat(self):
        spec="sx985 su870 sv870 sw993 st996 xt1* xu130 uy124 yt1* yv130* vw124 wt1*"
        saved=[]
        reserve=Reservations.reserve

        def record(domain, *args, **kwargs):
            kept=reserve(domain,*args,**kwargs)
            saved.append(tuple(domain.records))
            return kept

        with patch.object(Reservations, "reserve", record):
            inner=play(spec,[(22,0),INNER,INNER])
        self.assertEqual(saved,[((7,F(3,500)),),
                                ((11,F(1,250)),),
                                ((11,F(1,250)),(10,F(3,500)))])
        outer=play(spec,[(22,0),INNER,OUTER])
        self.assertEqual([inner.length,outer.length],[5462,3474])
        self.assertEqual(failures(inner),[5,8,9,11])
        self.assertEqual(failures(outer),[5,8])
        self.assertIn(("chain",1,(7,),True),inner.notes)
        self.assertIn(("chain",2,(10,11),True),inner.notes)
        self.assertIn(("chain",2,(10,11),False),outer.notes)

    def test_conditional_savings_requires_success(self):
        spec = "sy985 st1000 yt1* ya246 ab1 bc246 ct1* be1 ed247 dt3"
        for coins, cost in (([INNER, INNER], 1975), ([INNER, OUTER], 3956), ([OUTER], 2970)):
            w = play(spec, [(22,0)] + coins)
            self.assertEqual(w.length, cost)
            self.assertEqual(failures(w), [2,6] if len(coins)==2 else [2])
        self.assertEqual(play(spec, [(22, FULL-1)]).length, 1975)

    def test_shallowest_skipped_gate_read_before_pop(self):
        for end, cost in (([(22,2944401)],3487), ([(22,2944400),INNER],3487),
                          ([(22,2944400),OUTER],4861)):
            w = play(SKIP, [(22,2885680), INNER] + end)
            self.assertEqual(w.length, cost)
            self.assertEqual(failures(w), [1,3,7])
            self.assertIn(("chain", 1, (3,4,5), True), w.notes)
            self.assertEqual([n[1:] for n in w.notes if n[0]=="gap"],
                             [(F(156,1000),2885681),(F(149,1000),2944401)])

    def test_marked_prefix_and_cutoffs(self):
        coins = [(22,3296721), INNER]
        w = play(STRICT, coins, order="syt")
        self.assertEqual(failures(w), [1,4,7,12,15,18])
        self.assertEqual(w.length, 7199)
        expected = [0,1,2,3,4,3,2,0,6,7,10,11,12,13,14,15,16,17,18,17,16,14,13,11,10,6,19,20]
        self.assertEqual([a.edge for a in w.log], expected)
        for before, after, cost in (("vd199","vd217",7235),("vd199","vd218",5823),
                                    ("eu145","eu172",7253),("eu145","eu173",6621),
                                    ("jt1*","jt1",4435)):
            changed = play(STRICT.replace(before,after),coins,order="syt")
            self.assertEqual(changed.length,cost,(before,after,changed.notes))
            if before == "jt1*":
                self.assertEqual(changed.log[:-1],w.log[:len(changed.log)-1])

    def test_residual_integer_cut(self):
        short=STRICT.replace("yb95 bv240","yb90 bv76").replace("vd199 de200","vd120 de129")
        long=short.replace("bv76","bv77")
        for spec,cost in ((short,5485),(long,5985),(long.replace("de129","de130"),5487)):
            self.assertEqual(play(spec,[(22,0),INNER],order="syt").length,cost)

    def test_mark_tie_and_drop(self):
        tied=STRICT.replace("vd199","vd139")+" yk100 kf239 ft1*"
        w=play(tied,[(22,0),INNER],order="syt")
        self.assertEqual(w.length,6501)
        self.assertEqual([a.edge for a in w.log[-10:]],[11,10,21,22,23,22,21,6,19,20])
        self.assertIn(("mark",3,0,2),w.notes)

    def test_local_even_after_residual_would_be_zero(self):
        spec=("sa893 al1* aw239 wc200 cx1* xl40 sy747 yr1* rl149 rx209 yb95 bv240 vl1* "
              "vd199 de200 el1* eu145 uj144 jl1 lh1 ht1* hf1 ft2"+END)
        w=play(spec,[INNER,(22,0),INNER],order="syt")
        self.assertEqual(w.length,4439)
        self.assertEqual(failures(w),[1,4,7,12,15,20])
        self.assertEqual([e for e,ok in w.log[-2:]],[21,22])

    def test_new_gate_retry(self):
        spec = "sa893 at1* aw239 wc200 cg1 gt1* gb20 bt5"+END
        for coins in ([(22,0), INNER], [(22,FULL-1)]):
            w = play(spec,coins)
            self.assertEqual(w.length, 1358)
            self.assertTrue(any(n[0]=="retry" for n in w.notes))

    def test_equality_low_primary_and_local(self):
        # Take cap 524288 so lambda times cap is the integer 436907.
        base = "sa436907 at1* ab100000 bc100000 ct1 sz524280 zt3"
        self.assertEqual(play(base,cap=524288).length,636908)
        higher = base.replace("436907","436908")
        self.assertEqual(play(higher,[(22,0),OUTER],524288).length,1398099)
        local = "sa985 at1* ab249 bt1"+END
        self.assertEqual(play(local).length,1235)
        self.assertEqual(play("sa750 at1* ab249 bt1"+END).length,1000)

    def test_optimistic_boundary_above_low_threshold(self):
        spec = "sa844 at1* aw239 wc40* cx1 xg19 gh85 ht100* gb60 bd245 dt1 sc790 sg750 sh750"+END
        low = play(spec, [(22,0),INNER])
        high = play(spec.replace("sh750","sh751"), [(22,0),INNER,(22,2944401)])
        self.assertEqual(low.length, 3392)
        self.assertEqual(high.length, 3392)

    def test_outer_complements_and_ties(self):
        spec = "sb800 sy800 sx800 sc800 bv10 xw10 yv10 vt120 ct10* wt20* wv220*"
        for last, cost in ((INNER,2550),(OUTER,4150)):
            w = play(spec,[OUTER,INNER,last])
            self.assertEqual(w.length,cost)
            self.assertEqual([a for a in w.notes if a[0]=="split"],
                             [("split",4,False),("split",5,True),("split",7,last==INNER)])

    def test_source_entry_bridge_and_initial_knowledge(self):
        self.assertEqual(play("sa1 at1").length,2)
        self.assertEqual(play("sa1 at1* st3").length,5)
        self.assertEqual(play("sa1 at1",cap=1,ok=False).length,0)
        self.assertEqual(play("sa900 at1* st1001",ok=False).length,1800)
        self.assertEqual(play("sa900 at1* st1001",cap=1001,known={1}).length,1001)

class AcrossCaps(unittest.TestCase):
    def travel(self,spec,draws,k=None):
        g,s,t,failed=fixture(spec)
        w=World(g,s,t,failed)
        tape=Tape(draws)
        navigate(g,s,t,w.attempt,k=k,bitsource=tape,notes=w.notes)
        self.assertEqual(tape.draws,[])
        self.assertEqual(audit(g,s,t,failed,w.log),w.length)
        return w

    def test_restart_switch_after_k_minus_one(self):
        spec="sa8 at1* sb9 bt1* sc9 ct1"
        last=[self.travel(spec,[RESTART,(1,i)],2) for i in (0,1)]
        self.assertEqual([x.length for x in last],[44,26])
        self.assertEqual([failures(x) for x in last],[[1,3],[1]])
        self.assertEqual([a.edge for a in last[0].log],[0,1,0,2,3,2,4,5])
        self.assertEqual(self.travel(spec,[RESTART]).length,44)
        self.assertEqual(self.travel(spec,[RESTART],3).length,44)
        self.assertEqual(self.travel(spec,[RESTART],99).length,44)
        self.assertEqual(self.travel("sa1 at1",[RESTART],1).length,2)

    def test_switch_immediate_fixed_bit(self):
        spec="sa9 at1* sb9 bt1"
        costs=[self.travel(spec,[RESTART,(1,i)],1).length for i in (0,1)]
        self.assertEqual(costs,[28,10])
        self.assertEqual(self.travel("sa9 at1 sb9 bt1",[RESTART,(1,1)],1).length,10)
        self.assertEqual(self.travel("sa9 at1",[],0).length,10)

    def test_phase_and_shift_width(self):
        for index in (0,M-1):
            w=self.travel("sa9 at1",[PHASE,(20,index)])
            caps=[n[1] for n in w.notes if n[0]=="phase"]
            self.assertEqual(len(caps),1)
            self.assertTrue(10<=caps[0]<F(40,3))
            self.assertEqual(caps[0]==10,index==0)

    def test_replay(self):
        for spec, budget in product((LATE, AGAIN, STRICT, SKIP),(None,0,1,3)):
            g,s,t,f=fixture(spec)
            k=None if budget is None else len(f)+budget
            for seed in range(7):
                w=simulate(g,s,t,f,seed,strategy=navigate,k=k)
                replay(g,s,t,w.log,seed,strategy=navigate,k=k)
                self.assertEqual(audit(g,s,t,f,w.log),w.length)
                self.assertFalse(any(w.log[i].edge==a for i in range(len(w.log))
                                     for a,ok in w.log[:i] if not ok))

    def test_exact_integer_rescaling(self):
        g,s,t,closed=fixture(LATE)
        for scale in (F(1,37),2**1200):
            big=Graph(g.n,[(u,v,w*scale) for u,v,w in g.edges])
            world=World(big,s,t,closed)
            tape=Tape([(22,4068473),INNER])
            nav=OrderedTraveller(big,s,t,world.attempt,bitsource=tape,notes=world.notes)
            self.assertTrue(nav.phase(1000*scale*big.scale))
            self.assertEqual(tape.draws,[])
            self.assertEqual(world.length,3919*scale*big.scale)
            self.assertIn(("gap",F(3,200),4068474),world.notes)

    def test_edges_and_invalid_inputs(self):
        self.assertEqual(self.travel("ss1* st5* st5",[RESTART],2).length,5)
        g=Graph(3,[(0,1,5)])
        self.assertFalse(simulate(g,0,0,{0},2,strategy=navigate).log)
        with self.assertRaises(ValueError):
            simulate(g,0,2,(),2,strategy=navigate)
        with self.assertRaises(ValueError):
            navigate(g,0,1,lambda e: True,k=-1)
        with self.assertRaises(ValueError):
            OrderedTraveller(g,0,1,lambda e: True).phase(1.5)
        with self.assertRaises(ValueError):
            OrderedTraveller(g,0,1,lambda e: True).phase(0)
