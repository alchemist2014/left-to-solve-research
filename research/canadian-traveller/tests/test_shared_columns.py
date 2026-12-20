"""Tests of route column generation and exact integer shared lower bounds."""
import importlib.util
import itertools
import random
import unittest

from experiments.shared.model import Map
from experiments.shared.columns import Program, charges, penalty, pricing, verify, reduce_book


class FakePool:
    def __init__(self, full):
        self.full = full

    def weigh(self, tasks):
        out = []
        for s,t,bias,tolls in tasks:
            def cost(path):
                q = dict(path)
                return sum(w for a,k,w in tolls if q.get(a,0)>=k) + bias*sum(q.values())
            best = min(self.full[s,t], key=cost)
            out.append([cost(best), 1, best, []])
        return out


class Exact(unittest.TestCase):
    def test_dominance(self):
        x = ((0,1), (1,4))
        y = ((1,4),)
        z = ((1,2), (0,2))
        book = reduce_book({(1,2): [x,y,z,y], (3,4): [x,()]})
        self.assertEqual(book, {(1,2):[tuple(sorted(z)),y], (3,4):[()]})

    def test_cumulative_tolls(self):
        table = Map([(0,1,2)],[(0,0),(0,1)],[1,2,1])
        tolls = [(0,1,7),(0,2,13),(1,2,4),(1,3,8)]
        self.assertEqual(charges(((1,3),), tolls),12)
        self.assertEqual(penalty(table,0,10,tolls),2)
        self.assertEqual(penalty(table,4,10,tolls),22)
        self.assertEqual(penalty(table,None,10,tolls),22)
        self.assertEqual(penalty(table,None,10,[]),0)

    def test_clip(self):
        from experiments.shared.columns import clip, bound
        table = Map([(0,1),(2,)],[(0,0),(0,1),(1,0)], [1,1,1])
        full = {(0,1): [((0,2),)], (1,0): [((1,2),)], (2,3): [((2,1),)]}
        proof = {"den":12,"claims":[[0,1,24,[(0,1,12),(0,2,12)]],
                                  [1,0,24,[(1,1,12),(1,2,12)]],
                                  [2,3,7,[(2,1,7)]]]}
        for cap,goal in [(0,3),(2,2),(None,2)]:
            smaller = clip(FakePool(full),table,cap,proof)
            self.assertEqual(smaller["claims"][-1],proof["claims"][-1])
            self.assertEqual(bound(table,cap,smaller),goal)
            self.assertTrue(verify(FakePool(full),table,cap,smaller,goal))
            self.assertEqual(sum(w for s,t,w,b in smaller["claims"]),12*(goal-1)+7)

    def test_fake(self):
        table = Map([(0,), (1,)],[(0,0),(1,0)],[1,2])
        pool = FakePool({(1,2): [((0,1),),((1,1),)]})
        proof = {"den": 10, "claims":[[1,2,9,[[0,1,9],[1,1,9]]]]}
        self.assertTrue(verify(pool,table,0,proof,1))
        self.assertFalse(verify(pool,table,0,proof,2))
        proof["claims"][0][2] = 10
        self.assertFalse(verify(pool,table,0,proof,1))
        proof["claims"][0][2] = 9
        proof["claims"][0][3].pop()
        self.assertFalse(verify(pool,table,0,proof,1))
        proof["den"] = 0
        self.assertFalse(verify(pool,table,0,proof,1))


@unittest.skipUnless(importlib.util.find_spec("scipy"), "discovery uses scipy")
class Relaxation(unittest.TestCase):
    def test_price_new_columns(self):
        # Each initial route has its own arc. One new arc can serve them all.
        table = Map([(k,) for k in range(5)],[(k,0) for k in range(5)],[1]*5)
        full = {(k,k+1): [((k,1),), ((4,1),)] for k in range(4)}
        pool = FakePool(full)
        seed = {i:[choices[0]] for i,choices in full.items()}
        m = Program(table,0,seed)
        self.assertAlmostEqual(m.lp().value,4)
        self.assertEqual(len(m.integer()),4)
        sol = pricing(pool,table,0,seed,biases=[0])
        self.assertEqual(sol.best,1)
        self.assertTrue(verify(pool,table,0,sol.proof,sol.best))
        self.assertEqual(len(Program(table,0,sol.book).integer()),1)

    def test_completion(self):
        from experiments.shared.columns import complete
        table = Map([(0,),(1,)],[(0,0),(1,0)],[1,1])
        full = {(0,2): [((0,1),), ((1,1),)], (1,2): [((1,1),)]}
        subset = {i:[r[0]] for i,r in full.items()}
        class Tiny(FakePool):
            def extend(self,tasks,locked):
                out = []
                for s,t,u,w in tasks:
                    spare=w+[(a,1,u) for a in range(2) if a not in locked and u]
                    price,d,path,_=self.weigh([(s,t,0,spare)])[0]
                    out.append([price,d,path,spare])
                return out
        pool = Tiny(full)
        opt = Program(table,0,subset)
        self.assertAlmostEqual(opt.lp(interior=True).value,2,places=5)
        sol = complete(pool,table,0,subset,unit=100000,rounds=5)
        self.assertEqual(sol.best,1)
        self.assertTrue(verify(pool,table,0,sol.proof,1))
        self.assertEqual(len(Program(table,0,sol.book).integer()),1)

    def test_exact_cost_and_lower(self):
        rng = random.Random(9988)
        table = Map([(0,1),(2,3),(4,5)],[(a,b) for a in range(3)
                    for b in (0,1)], [1,2,1,2,1,2])
        for r in range(15):
            def route():
                return tuple(sorted((2*k+rng.randrange(2),1+rng.randrange(2))
                             for k in rng.sample(range(3),1+rng.randrange(3))))
            full = {(k,k+9):[route() for _ in range(3)] for k in range(5)}
            pool = FakePool(full)
            seed = {i:[v[0]] for i,v in full.items()}
            for cap in (0,3):
                def objective(paths):
                    paid = set()
                    for path in paths:
                        for a,q in path:
                            raw = table.chains[a//2][::(-1 if a%2 else 1)]
                            paid.update(raw[-q:])
                    return len({x//2 if cap else x for x in paid})
                expected = min(map(objective, itertools.product(*full.values())))
                m = Program(table,cap,full)
                self.assertEqual(len(m.integer()),expected)
                open_dual = m.lp(interior=True)
                self.assertAlmostEqual(open_dual.value,m.lp().value,places=4)
                sol = pricing(pool,table,cap,seed,biases=[1000,0])
                self.assertTrue(verify(pool,table,cap,sol.proof,sol.best))
                self.assertLessEqual(sol.best,expected)
                self.assertAlmostEqual(sol.lp.value,m.lp().value,places=5)
                self.assertGreaterEqual(sol.best, int(sol.lp.value-1.e-4))


if __name__ == "__main__":
    unittest.main()
