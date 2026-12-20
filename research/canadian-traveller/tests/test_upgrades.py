"""Physical-world differential tests for a common upgrade scorer, from project root."""
from collections import Counter
from itertools import permutations, combinations
import json
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory
import unittest

from experiments.shared_audit.raw_cases import Case, mask

from experiments.staged.upgrades import aggregate, offers, report_totals
from experiments.staged_audit.upgrades import programs, execute


def intervals(case, cap):
    """Every legal physical interval, including overlap and long singletons."""
    available = {}
    for e, (_, _, ids) in enumerate(case.chains):
        for i in range(len(ids)):
            for j in range(i+1, len(ids)+1):
                cm = sum(case.rows[q][2] for q in ids[i:j])
                if j == i+1 or cap < 0 or cm <= cap:
                    available[e, i, j-i] = mask(ids[i:j])
    return available


def canonical(case, legal, paid):
    """Select from all intervals by maximum new coverage then shortest extent."""
    kept = set()
    for e, (u, v, ids) in enumerate(case.chains):
        holes = [q for q in ids if not (paid >> q & 1)]
        if not holes:
            continue
        for entry, end in ((u, holes[-1]), (v, holes[0])):
            if (e, entry) not in case.arc_at:
                continue
            choices = [(-((bits & ~paid).bit_count()), z[2], z)
                       for z, bits in legal.items() if z[0] == e and bits >> end & 1]
            kept.add(min(choices)[2])
    return sorted(kept)


def best(paths, paid):
    return min((d for (d, _), need in paths.items() if not (need & ~paid)), default=None)


def network(*paths):
    return Case(2, [0, 1], [(0, 1, path) for path in paths])


def corridor(case, lengths):
    return next(e for e, (_, _, ids) in enumerate(case.chains)
                if [case.rows[q][2] for q in ids] == lengths)


def representatives(case, legal, paid):
    singles = canonical(case, legal, paid)
    pairs = set(combinations(singles, 2))
    for e, (u, v, ids) in enumerate(case.chains):
        for entry in (u,v):
            if (e,entry) not in case.arc_at:
                continue
            covered=paid
            chosen=[]
            for _ in range(2):
                unpaid=[q for q in ids if not (covered >> q & 1)]
                if not unpaid: break
                end=unpaid[-1] if entry==u else unpaid[0]
                choices=[(-((bits & ~covered).bit_count()),q[2],q) for q,bits in legal.items()
                         if q[0]==e and bits>>end & 1]
                chosen.append(min(choices)[-1])
                covered|=legal[chosen[-1]]
            if len(chosen)==2:
                pairs.add(tuple(sorted(chosen)))
    return singles, sorted(pairs)

def oracle(case, truth, cap, fixed, trips):
    legal=intervals(case,cap)
    known=0
    for q in fixed:
        known|=legal[q]
    singles,pairs=representatives(case,legal,known)
    allchoices=list(combinations(legal,2))
    optimum=Counter()
    represented=Counter()
    data=[]
    for s,t in trips:
        paths=truth[s,t][1]
        base=best(paths,known)
        one={q:base-best(paths,known|bits) for q,bits in legal.items()}
        two={(q,r):base-best(paths,known|legal[q]|legal[r]) for q,r in allchoices}
        optimum.update(one)
        optimum.update(two)
        single=[[ *q,one[q]] for q in singles if one[q]]
        joint=[]
        for q,r in pairs:
            gain=two[q,r]
            represented[q,r]+=gain
            if q[0]==r[0]:
                if gain:
                    joint.append([*q,*r,gain])
            elif gain>max(one[q],one[r]):
                joint.append([*q,*r,gain])
        for q in singles:
            represented[q]+=one[q]
        data.append([s,t,base,single,joint])
    if max(optimum.values(),default=0)!=max(represented.values(),default=0):
        raise ValueError(('canonical pair loses optimum',cap,fixed,optimum,represented))
    return data,max(optimum.values(),default=0)

class Upgrades(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.bins = programs(Path(tmp.name))

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name)

    def start(self, case):
        self.case = case
        case.export(self.path)
        self.truth = case.truth()

    def verify(self, cap, fixed=(), rounds=1, trips=None):
        if trips is None:
            trips = [(s, t) for t, s in permutations(self.case.sites, 2)]
        legal = intervals(self.case, cap)
        paid = 0
        for q in fixed:
            paid |= legal[q]
        fixed = list(fixed)
        result = []
        for _ in range(rounds):
            records = execute(self.bins, self.path/'index.txt', cap, fixed, trips, False)
            kept = canonical(self.case, legal, paid)
            totals = Counter()
            for (s,t), (u,v,d,annotated,extra) in zip(trips, records, strict=True):
                self.assertEqual(extra, [])
                paths = self.truth[s,t][1]
                baseline = best(paths, paid)
                self.assertEqual([u,v,d], [s,t,baseline])
                actual = {}
                for e,a,n,g,x,y in annotated:
                    self.assertLessEqual(a,x)
                    self.assertLessEqual(x,y)
                    self.assertLess(y,a+n)
                    self.assertNotIn(e,actual)
                    actual[e] = (x,y,g)
                gains = {}
                for q,bits in legal.items():
                    e,a,n = q
                    x,y,g = actual.get(e,(0,0,0))
                    implied = g if a<=x and y<a+n else 0
                    true = baseline - best(paths, paid | bits)
                    self.assertEqual(implied,true,(annotated,q,cap))
                    gains[q] = true
                expected = [[*q,gains[q]] for q in kept if gains[q]>0]
                self.assertEqual([z[:4] for z in annotated], expected)
                result.append([s,t,d,expected])
                totals.update(gains)
            maximum = max(totals.values(),default=0)
            if maximum:
                winner = min(q for q in kept if totals[q]==maximum)
                paid |= legal[winner]
                fixed.append(winner)
        return result

    def assert_invalid(self, data):
        for binary in self.bins:
            for option in ([], ['single']):
                proc = subprocess.run([binary, self.path/'index.txt', *option], input=data,
                                       capture_output=True, text=True, timeout=20)
                self.assertNotEqual(proc.returncode, 0, (binary, data))

    def test_exact_deadline_then_one_centimetre(self):
        self.start(network([5, 5, 1], [20]))
        self.assertEqual(self.verify(0), [[56, 37, 11, []], [37, 56, 11, []]])
        self.start(network([5, 5, 1], [19]))
        e = corridor(self.case, [5, 5, 1])
        self.assertEqual(self.verify(0, rounds=2), [
            [56, 37, 11, []], [37, 56, 19, [[e, 2, 1, 8]]],
            [56, 37, 11, []], [37, 56, 11, []]])
        self.start(network([5, 5, 1]))
        self.assertEqual(self.verify(-1), [[56, 37, 11, []], [37, 56, 11, []]])

    def test_optimistic_cutoff_and_partial_retreat(self):
        self.start(network([(1, 1), 3], [8]))
        self.assertEqual(self.verify(2)[1][3][0][-1], 4)
        self.start(network([3, (1, 1)], [8]))
        self.assertEqual(self.verify(0)[1][3], [])
        self.start(network([(1, 1), 3], [9]))
        self.assert_invalid('2 0 37 56')

    def test_paid_holes_and_long_singletons(self):
        for middle, end, cap in ((9, 6, 21), (26, 1, 28)):
            self.start(network([(1, 1), end, middle, end], [34]))
            e = corridor(self.case, [1, end, middle, end])
            fixed = [(e, 2, 1)]
            self.assertEqual(self.verify(cap-1, fixed)[1][3], [])
            self.assertEqual(self.verify(cap, fixed)[1][3], [[e, 1, 3, 33-cap]])
            self.verify(-1, [(e, 1, 2), (e, 2, 2)], rounds=2)

    def test_ties_and_opposite_ends(self):
        self.start(network([1, 7, 1], [10]))
        e = corridor(self.case, [1, 7, 1])
        self.assertEqual(self.verify(0, rounds=3), [
            [56, 37, 10, [[e, 0, 1, 1]]], [37, 56, 10, [[e, 2, 1, 1]]],
            [56, 37, 9, []], [37, 56, 10, [[e, 2, 1, 1]]],
            [56, 37, 9, []], [37, 56, 9, []]])
        self.assertEqual(self.verify(-1)[0][-1], [[e, 0, 3, 1]])
        self.start(network([(1, 1), 4], [(1, 1), 4], [7]))
        self.assertEqual(len(self.verify(0, rounds=2)[1][3]), 2)

    def test_shared_winner_is_never_individually_best(self):
        links = [(2, 3, [(1, 1), 10])]
        for s in (0, 1):
            links.extend([(s, 3, [(1, 1), 8]), (s, 3, [(18, 1)]),
                          (s, 2, [(1, 1)]), (3, s, [(100, 1)])])
        self.start(Case(4, [0, 1, 3], links))
        rows = self.verify(-1, rounds=3, trips=[(37, 75), (56, 75)])
        self.assertEqual([r[2] for r in rows], [18, 18, 12, 12, 9, 12])
        self.assertEqual([sorted(z[3] for z in r[3]) for r in rows[:2]], [[6, 9], [6, 9]])

    def test_greedy_two_can_be_arbitrarily_poor(self):
        # For N > cap+1 the fastest route needs two separate answers.
        # Greedy saves one centimetre. Buying its two last steps saves N.
        for n, cap in ((12, 0), (1000000, 25000)):
            self.start(network([(1, 1), (n-2, 1), (1, 1)],
                               [(1, 1), (2*n-2, 1)], [2*n]))
            e = corridor(self.case, [1, n-2, 1])
            observed = self.verify(cap, rounds=3)
            self.assertEqual([row[2] for row in observed[1::2]], [2*n, 2*n-1, 2*n-1])
            self.assertEqual(self.verify(cap, [(e, 1, 1), (e, 2, 1)])[1][2], n)
            self.assertIn([e, 2, 1, n], self.verify(cap, [(e, 1, 1)])[1][3])

    def test_every_paid_mask(self):
        for steps in ([5, 3, 9, 4], [5, 3, (9, 1), 4, 1]):
            self.start(network(steps, [24]))
            e = corridor(self.case, [q if type(q) is int else q[0] for q in steps])
            choices = range(len(steps))
            for cap in (0, 8, 13, -1):
                for bits in range(1 << len(steps)):
                    fixed = [(e, j, 1) for j in choices if bits >> j & 1]
                    self.verify(cap, fixed, rounds=2)

    def test_seeded_mixed(self):
        rng = random.Random(615054)
        checked = 0
        for seed in range(20):
            links = []
            for u, v in ((0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (2, 0), (1, 3), (0, 1)):
                steps = [(rng.randint(1, 16), rng.choice((1, 3))) for _ in range(rng.randint(1, 4))]
                links.append((u, v, steps))
            self.start(Case(4, [0, 1, 2, 3], links, seed=seed))
            for cap in (0, 11, 25, -1):
                legal = intervals(self.case, cap)
                fixed = [q for q in legal if q[-1] == 1 and rng.getrandbits(1)]
                paid = mask(self.case.chains[e][2][i] for e, i, _ in fixed)
                trips = [(s, t) for t, s in permutations(self.case.sites, 2)
                         if best(self.truth[s, t][1], paid) is not None]
                if trips:
                    self.verify(cap, fixed, rounds=3, trips=trips)
                    checked += len(trips)
        self.assertGreater(checked, 300)

    def test_bad_inputs(self):
        self.start(network([1, 7, 1], [10]))
        e = corridor(self.case, [1, 7, 1])
        for plan in [
            '0 0',
            '0 0 56', '0 0 37 37', '0 0 56 37 56 37',
            '0 0 37 56 56 37', '0 0 56 37 junk', '0 0 56 99',
            f'0 2 {e} 1 1 {e} 1 1 56 37', f'7 1 {e} 1 2 56 37',
            f'-1 1 {e} 2 2 56 37', f'0 1 {e} 0 0 56 37', '-2 0 56 37'
        ]:
            with self.subTest(plan=plan):
                self.assert_invalid(plan)


    def pairs(self,cap,fixed=(),trips=None):
        if trips is None:
            legal=intervals(self.case,cap)
            known=0
            for q in fixed:
                known|=legal[q]
            trips=[(s,t) for t,s in permutations(self.case.sites,2)
                   if best(self.truth[s,t][1],known) is not None]
        if not trips:return 0
        expected,answer=oracle(self.case,self.truth,cap,fixed,trips)
        ledger=execute(self.bins,self.path/'index.txt',cap,fixed,trips,True)
        rows=[[s,t,d,[x[:4] for x in one],two] for s,t,d,one,two in ledger]
        self.assertEqual(rows,expected,(cap,self.case.chains))
        scored=aggregate([(offers(r[3],1),offers(r[4],2)) for r in rows])
        self.assertEqual(scored['overall'],answer)
        return answer

    def test_different_chains_each_useless_alone(self):
        self.start(Case(3,[0,1,2],[(0,1,[(1,1),4]),(1,2,[(5,1)]),(0,2,[17])]))
        self.assertEqual(self.pairs(0,trips=[(37,75)]),7)
        self.assertEqual(self.pairs(-1,trips=[(37,75)]),7)

    def test_same_chain_both_directions(self):
        self.start(network([1,7,1],[10]))
        self.assertEqual(self.pairs(0),2)
        self.assertEqual(self.pairs(8),2)
        self.assertEqual(self.pairs(-1),2)
        self.start(network([(1,1),(10,1),(1,1)],[(1,1),(22,1)],[24]))
        self.assertEqual(self.pairs(0),12)
        self.assertEqual(self.pairs(5),12)

    def test_all_paid_masks(self):
        for steps in ([1,5,7,3,1],[(1,1),2,21,1,1]):
            self.start(network(steps,[28]))
            e=next(k for k,(_,_,ids) in enumerate(self.case.chains) if len(ids)==5)
            for cap in (0,3,7,23,-1):
                for bits in range(32):
                    fixed=[(e,j,1) for j in range(5) if bits>>j & 1]
                    self.pairs(cap,fixed)

    def test_seeded(self):
        rng=random.Random(493755)
        for k in range(60):
            links=[]
            for u,v in ((0,1),(1,2),(2,3),(3,0),(0,2),(1,3),(1,2),(0,3)):
                steps=[(rng.randint(1,15),rng.choice([1,1,3])) for _ in range(rng.randint(1,3))]
                links.append((u,v,steps))
            case=Case(4,[0,1,2,3],links,seed=20+k)
            self.start(case)
            for cap in (0,9,-1):
                fixed=[q for q in intervals(case,cap) if q[-1]==1 and rng.random()<0.3]
                self.pairs(cap,fixed)

    def test_crossings(self):
        d=(1<<54)//3 - 100
        backup=2*d-10
        left=[0,*range(3,32)]
        right=[1,*range(32,61)]
        links=[(0,1,[1,d-2,1]),(0,1,[backup]),(0,2,[1,7,1]),(0,2,[10])]
        links.extend((0,i,[1]) for i in left[1:])
        links.extend((1,i,[1]) for i in right[1:])
        case=Case(61, list(range(61)), links)
        keys=list(case.sites)
        cross={(keys[a],keys[b]) for a in left for b in right}
        pairs=cross | {(b,a) for a,b in cross} | {(keys[0],keys[2]),(keys[2],keys[0])}
        pairs=sorted(pairs,key=lambda p:p[::-1])
        case.export(self.path)
        rows=execute(self.bins,self.path/'index.txt',-1,[],pairs,False)
        gains=report_totals(rows)
        expected=(len(pairs)-2)*(backup-d)
        self.assertGreater(expected,1<<63)
        self.assertEqual(max(gains.values()),expected)
