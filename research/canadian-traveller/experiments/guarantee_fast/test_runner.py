"""Check both sets of seven policies against a vertex-deletion oracle."""
from functools import lru_cache
from heapq import heappop, heappush
from itertools import product
from math import inf
import os
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory
import unittest

RUNNER = Path(os.environ["CTP_GUARANTEE_RUNNER"]).absolute() if os.environ.get("CTP_GUARANTEE_RUNNER") else None
HI = (1 << 64)-1


def line(*items):
    return " ".join(map(str, items))+"\n"


def graph(n,edges):
    return line(n,len(edges))+"".join(line(*row) for row in edges)


def request(i,s,t,mode,closed):
    return line(i,s,t,mode,len(closed),*closed)


def expected(i,cost,steps,queries):
    return line(i,cost,len(steps),*steps,len(queries),*(x for q in queries for x in q)).rstrip()


class Oracle:
    """No production imports. Determine postdominators by removing each vertex."""

    def __init__(self,n,edges,fewer=False):
        self.n,self.edges = n,edges
        self.fewer = fewer
        self.local = [set() for _ in range(n)]
        self.out = [[] for _ in range(n)]
        self.inc = [[] for _ in range(n)]
        for e,(a,b,w,ab,ba) in enumerate(edges):
            for u,v,permitted,back in ((a,b,ab,ba),(b,a,ba,ab)):
                self.local[u].add(e)
                if u!=v and permitted:
                    self.out[u].append((v,w,e,back))
                    self.inc[v].append((u,e))

    def reverse(self,t,failed,missing=None):
        seen = {t} if t!=missing else set()
        stack = list(seen)
        while stack:
            for p,e in self.inc[stack.pop()]:
                if p!=missing and p not in seen and e not in failed:
                    seen.add(p)
                    stack.append(p)
        return seen

    @lru_cache(maxsize=100)
    def plan(self,t,failed,pricing):
        live = self.reverse(t,failed)
        dom = {u:set() for u in live}
        for x in live:
            for u in live-self.reverse(t,failed,x):
                dom[u].add(x)
        parent = {u:max(dom[u]-{u},key=lambda z:len(dom[z])) for u in live if u!=t}
        parent[t] = t
        # Bellman-Ford and explicit computation of the winning predecessor.
        dist = [inf]*self.n
        dist[t] = 0
        def score(u,v,w,e,back):
            toll = 0 if back else (0,100000*(v!=parent[u]),10000,50000,2*w,7*w,15*w)[pricing]
            return (dist[v]+w+toll,dist[v],v,e)
        for _ in range(len(live)-1):
            changed = False
            for u in live-{t}:
                for v,w,e,back in self.out[u]:
                    if e not in failed:
                        d = score(u,v,w,e,back)[0]
                        if d<dist[u]:
                            dist[u] = d
                            changed = True
            if not changed:
                break
        pred = {}
        for u in live-{t}:
            _,_,v,e = min(score(u,*a) for a in self.out[u] if a[2] not in failed)
            pred[u] = (e,v)
        return dist,parent,pred

    def bounded(self,v,targets,seen,hidden):
        best = {v:(0,0)}
        heap = [(0,0,v,())]
        count = 0
        while heap and count<(65536 if self.fewer else 128):
            q,d,x,path = heappop(heap)
            if best[x]!=(q,d):
                continue
            count += 1
            if x in targets:
                return d,path
            for y,w,e,_ in self.out[x]:
                if e in seen and e in hidden:
                    continue
                a = q+(e not in seen),d+w
                if a<best.get(y,(inf,inf)):
                    best[y] = a
                    heappush(heap,(*a,y,path+(e,)))
        return inf,()

    def trip(self,s,t,mode,failures):
        optimum = self.plan(t,frozenset(failures),0)[0][s]
        pricing = mode if self.fewer else int(mode>=5)
        if self.fewer:
            mode = 4
        hidden = set(failures)
        u,spent,budget = s,0,None
        seen,marked = set(),{s,t}
        steps,queries = [],[]

        def segment(x,targets):
            ids = []
            while x not in targets:
                e,x = pred[x]
                ids.append(e)
            return ids

        def confirm(ids):
            for edge in ids:
                if edge not in seen:
                    queries.append((len(steps),edge))
                    seen.add(edge)
                    if edge in hidden:
                        return False
            return True

        while u!=t:
            seen.update(self.local[u])
            failed = frozenset(seen & hidden)
            dist,parent,pred = self.plan(t,failed,pricing)
            if u not in pred:
                if mode!=6 and optimum!=inf:
                    raise AssertionError("guaranteed arm stranded")
                return -1,steps,queries
            if budget is None:
                budget = {2:dist[u]//4,3:dist[u]}.get(mode,0)
            e,v = pred[u]
            moves = [e]
            debit = 0
            if mode==0:
                moves = segment(u,{t})
                witness = moves
            elif mode in (1,2,3) and v!=parent[u]:
                _,_,w,ab,ba = self.edges[e]
                if ab and ba and 2*w<=budget:
                    debit,witness = 2*w,[]
                else:
                    length,witness = self.bounded(v,{u},seen,hidden) if budget>w else (inf,())
                    if length+w<=budget:
                        debit = length+w
                    else:
                        moves = segment(u,{parent[u]})
                        witness = moves
            elif mode in (4,5):
                # Recompute the closure from scratch to check incremental marks.
                while True:
                    add = {parent[x] for x in marked}
                    add.update(a for x in marked for a,i in self.inc[x] if i in seen-hidden)
                    if add<=marked:
                        break
                    marked.update(add)
                length,witness = self.bounded(v,marked,seen,hidden)
                if length==inf:
                    witness = segment(v,marked)
            else:
                witness = []
            if not confirm(witness):
                continue
            budget -= debit
            for edge in moves:
                seen.update(self.local[u])
                if edge in hidden or edge not in seen:
                    raise AssertionError("bad movement")
                steps.append(edge)
                if len(steps) > (len(hidden)+1)*(self.n-1):
                    raise AssertionError("failed progress")
                spent += self.edges[edge][2]
                check,u = pred[u]
                if check!=edge:
                    raise AssertionError("unexpected edge")
        if (spent<optimum or (mode<=1 and spent!=optimum) or
                (mode==2 and 4*spent>5*optimum) or (mode==3 and spent>2*optimum)):
            raise AssertionError("distance violation")
        return spent,steps,queries


class TraceChecks:
    fewer = False

    @classmethod
    def setUpClass(cls):
        if RUNNER is None or not RUNNER.is_file():
            raise FileNotFoundError(f"build {RUNNER} first or set CTP_GUARANTEE_RUNNER")
        cls.scratch = TemporaryDirectory()
        cls.path = Path(cls.scratch.name)/"links.txt"

    @classmethod
    def tearDownClass(cls):
        cls.scratch.cleanup()

    def submit(self,data,rows,ok=True,args=None):
        self.path.write_text(data)
        if args is None:
            args = ("--fewer",) if self.fewer else ()
        result = subprocess.run([RUNNER,self.path,*args],input=rows,text=True,
                                capture_output=True,timeout=60)
        if ok:
            self.assertEqual(result.returncode,0,result.stderr)
            self.assertEqual(result.stderr,"")
        else:
            self.assertNotEqual(result.returncode,0)
            self.assertTrue(result.stderr)
            self.assertEqual(result.stdout,"")
        return result.stdout.splitlines()

    def compare(self,n,edges,cases):
        oracle = Oracle(n,edges,self.fewer)
        lines = self.submit(graph(n,edges),"".join(request(HI-i,*c) for i,c in enumerate(cases)))
        self.assertEqual(len(lines),len(cases))
        for i,c in enumerate(cases):
            self.assertEqual(lines[i],expected(HI-i,*oracle.trip(*c)),(n,i,c,edges))
        oracle.plan.cache_clear()
        return lines

    def test_all_triangles(self):
        for flags in product(range(4),repeat=3):
            edges = [(u,v,w,f&1,f>>1) for (u,v,w),f in zip(((0,1,1),(1,2,1),(0,2,6)),flags)]
            cases = [(s,t,m,tuple(e for e in range(3) if mask>>e&1))
                     for t,s,mask,m in product(range(3),range(3),range(8),range(7))]
            self.compare(3,edges,cases)

    def test_random_mixed_multigraphs(self):
        rng = Random(180476)
        for n in (4,7,13,23):
            edges = [(i,(i+1)%n,rng.choice((1,2,100000)),1,0) for i in range(n)]
            edges.extend((rng.randrange(n),rng.randrange(n),rng.choice((1,7,120000)),
                          rng.randrange(2),rng.randrange(2)) for _ in range(2*n))
            cases = []
            for _ in range(100):
                s,t = rng.sample(range(n),2)
                bad = tuple(rng.sample(range(len(edges)),rng.randint(0,n)))
                cases.extend((s,t,m,bad) for m in range(7))
            self.compare(n,edges,cases)

    def test_high_weight_near_limits_and_no_links(self):
        n = 1<<60
        edges = [(0,1,n-1,1,0),(1,2,n,1,0),(0,2,2*n,1,0)]
        self.compare(3,edges,[(0,2,m,h) for h in ((),(1,)) for m in range(7)])
        self.compare(2,[],[(s,1,m,()) for s in (0,1) for m in range(7)])

    def test_answer_after_cache_eviction(self):
        # Nine incident closures give more than 256 optimistic graphs.
        n = 194
        edges = [(0,i,1,1,1) for i in (1,2,3,67,68,69,130,131,132)]
        edges.extend((i,n-1,i+1,1,0) for i in (1,2,3,67,68,69,130,131,132))
        edges.append((0,n-1,1000,1,0))
        # Every shortest path except the direct one has a reversible
        # first step. Its successor's only exit toward t is immediate.
        requests,answers = [],[]
        for mask in (*range(512),0,510,300,1,2):
            failed = tuple(e for e in range(9) if mask>>e&1)
            first = next((i for i in range(9) if i not in failed),None)
            steps = [18] if first is None else [first,9+first]
            cost = sum(edges[e][2] for e in steps)
            for m in range(7):
                i = len(requests)
                requests.append(request(i,0,n-1,m,failed))
                checks = [(0,steps[1])] if not self.fewer and m<=1 and first is not None else []
                if not self.fewer and m==2 and first is not None and cost//4<2:
                    checks = [(0,steps[1])]
                answers.append(expected(i,cost,steps,checks))
        self.assertEqual(self.submit(graph(n,edges),"".join(requests)),answers)

    def test_marked_search_limit_counts_nonstale_vertices(self):
        limit = 65536 if self.fewer else 128
        codes = range(7) if self.fewer else (4,5)
        # A stale entry for 3 precedes k leaves. The target settles at k+3.
        for k in (limit-3,limit-2):
            edges = [(0,1,1,1,0),(1,2,1000000,1,0),(0,2,2000000,1,0),
                     (1,3,2,1,0),(1,3,1,1,0),(3,2,1,1,0)]
            edges.extend((1,4+i,3,1,0) for i in range(k))
            rows = "".join(request(m,0,2,m,()) for m in codes)
            checks = [(0,1),(1,5)] if k+3==limit else [(0,4),(0,5)]
            got = self.submit(graph(k+4,edges),rows)
            self.assertEqual(got,[expected(m,3,[0,4,5],checks) for m in codes])


class SevenArms(TraceChecks, unittest.TestCase):

    def test_chain_dependency_and_multiple_failed_exits(self):
        edges = [(0,1,1,1,0),(1,2,1,1,0),(2,3,1,1,0),(2,3,2,1,0),
                 (0,3,200000,1,0),(3,4,1,1,0)]
        cases = [(0,4,m,h) for h in ((2,3),(),(1,),(3,)) for m in range(7)]
        got = self.compare(5,edges,cases)
        self.assertEqual(got[0],expected(HI,200001,[4,5],[(0,1),(0,2),(0,3),(0,5)]))
        self.assertEqual(got[1],expected(HI-1,200001,[4,5],[(0,1),(0,2),(0,3)]))
        self.assertEqual(got[6],expected(HI-6,-1,[0,1],[]))

    def test_revisit_and_chronology(self):
        edges = [(0,1,1,1,1),(1,4,13,1,0),(0,2,1,1,0),(2,3,1,1,0),
                 (3,4,15,1,0),(0,4,20,1,0)]
        got = self.compare(5,edges,[(0,4,m,h) for h in ((1,),(1,4),()) for m in range(7)])
        self.assertEqual(got[2],expected(HI-2,19,[0,0,2,3,4],[(2,3),(2,4)]))

    def test_negative_return_answer_and_mark_refresh(self):
        edges = [(0,1,1,1,0),(1,2,1,1,0),(2,0,1,1,0),(1,3,11,1,0),(0,3,14,1,0)]
        got = self.compare(4,edges,[(0,3,m,h) for h in ((1,),(1,3),(),(3,)) for m in range(7)])
        self.assertEqual(got[2],expected(HI-2,12,[0,3],[(0,1),(0,3)]))
        self.assertEqual(got[4],expected(HI-4,12,[0,3],[(0,1),(0,3)]))
        self.assertEqual(got[16],expected(HI-16,12,[0,3],[(0,1)]))

    def test_bounded_search_with_stale_entry(self):
        for k in (125,126):
            edges = [(0,1,1,1,0),(1,2,1000,1,0),(0,2,2000,1,0),(1,3,2,1,0)]
            edges.extend((1 if i==0 else i+2,i+3,1,1,0) for i in range(k))
            edges.append((k+2,0,1,1,0))
            got = self.compare(k+3,edges,[(0,2,3,())])
            checks = [(0,4+i) for i in range(k)] if k==125 else [(0,1)]
            self.assertEqual(got[0],expected(HI,1001,[0,1],checks))

    def test_cache_and_ties(self):
        edges = [(0,2,2,1,0),(0,1,2,1,0),(0,1,2,1,0),(2,3,2,1,0),(1,3,2,1,0),
                 (1,1,1,1,1),(0,2,1,0,0),(3,0,100004,0,1)]
        cases = [(0,t,m,h) for t in (3,2,3) for h in ((),(4,),(1,),(1,2,3),(3,4))
                 for m in range(7)]
        got = self.compare(4,edges,cases)
        self.assertEqual(got[0],expected(HI,4,[1,4],[(0,4)]))
        self.assertEqual(got[5],expected(HI-5,100004,[7],[]))
        self.compare(190,edges,cases)

    def test_iterative_chain(self):
        n = 20001
        edges = [(u,u+1,1,1,0) for u in range(n-1)]
        rows = "".join(request(m,0,n-1,m,()) for m in range(7))
        got = self.submit(graph(n,edges),rows)
        for m in range(7):
            qs = [(0,e) for e in range(1,n-1)] if m==0 else []
            self.assertEqual(got[m],expected(m,n-1,range(n-1),qs))

    def test_invalid(self):
        good = "2 1\n0 1 1 1 0\n"
        for bad in ("","0 0\n","1 2\n","2 1\n0 1 0 1 0\n","2 1\n0 2 1 1 0\n",
                    f"2 1\n0 1 {1<<62} 1 0\n","2 1\n0 1 2 3 0\n","2 1\n0 1 1 0 -1\n",
                    "2 2\n0 1 1 1 0 1 0 2 0\n",good+"0 1 1 1 1\n"):
            self.submit(bad,"",ok=False)
        for bad in ("\n","1 0 1 -1 0\n","0 1 2 1 0\n","0 0 1 7 0\n","0 0 1 -2 0\n",
                    "0 0 1 0 1 1\n","0 0 1 1 0 4\n","0 0 1 1 1\n",f"{HI+1} 0 1 1 0\n"):
            self.submit(good,bad,ok=False)
        self.submit("2 2\n0 1 1 1 0\n0 1 2 1 1\n","1 0 1 2 2 1 1\n",ok=False)


class FewerChecks(TraceChecks, unittest.TestCase):
    fewer = True

    def test_prices_and_clear_and_failed_cache_keys(self):
        # Parallel links. Only edge 1 itself permits a return. Edge 0 goes
        # to an unavoidable vertex and is exempt only under previous.
        scores = (2000,2000,12000,52000,6000,16000,32000)
        order = (6,2,4,1,0,3,5)
        for b in (4000,6000,9000,12000,14000,16000,24000,32000,42000,52000,56000):
            edges = [(1,0,2000,0,1),(0,1,b,1,1),(1,0,3000,1,0)]
            cases = [(s,t,m,h) for s,t,h in ((0,1,()),(0,1,(2,)),(0,1,(0,)),
                                             (0,1,()),(1,0,()),(0,1,(2,)),(0,1,()))
                     for m in order]
            got = self.compare(194,edges,cases)
            for i,(s,t,m,h) in enumerate(cases):
                if s==0:
                    e = int(0 in h or scores[m]>b)
                    self.assertEqual(got[i],expected(HI-i,edges[e][2],[e],[]))

    def test_previous_charges_only_optional_one_way_heads(self):
        edges = [(0,2,2000,1,0),(2,1,1,1,1),(0,1,80000,1,1)]
        cases = [(0,1,m,h) for h in ((),(1,),(2,),()) for m in range(7)]
        got = self.compare(3,edges,cases)
        for m in range(7):
            route = (80000,[2],[]) if m==1 else (2001,[0,1],[(0,1)])
            self.assertEqual(got[m],expected(HI-m,*route))

    def test_witness_uses_physical_length_and_replans(self):
        edges = [(0,2,1,1,0),(0,1,500000,1,0),(2,1,4,1,0),(2,1,6,1,1)]
        cases = [(0,1,m,h) for h in ((),(2,3),(2,),(3,),()) for m in range(7)]
        got = self.compare(3,edges,cases)
        for m in range(7):
            cost,steps = (5,[0,2]) if m<2 else (7,[0,3])
            self.assertEqual(got[m],expected(HI-m,cost,steps,[(0,2)]))
            self.assertEqual(got[7+m],expected(HI-7-m,500000,[1],[(0,2),(0,3)]))
        edges = [(0,2,1,1,1),(0,1,500000,1,0),(2,1,1,1,0)]
        got = self.compare(3,edges,[(0,1,m,(2,)) for m in range(7)])
        for m in range(7):
            self.assertEqual(got[m],expected(HI-m,500002,[0,0,1],[]))

    def test_wide_planning_product_sum_and_heap(self):
        # The two one-way edges together score 2^64 + 2*scale. The
        # mandatory prefix forces extraction of that label from the heap.
        for m,h in ((5,1<<61),(6,1<<60)):
            for a,b in ((1,h+1),(h//2+1,h//2+1)):
                edges = [(0,2,a,1,0),(2,1,b,1,0),(0,1,100,1,1),(3,0,1,1,1)]
                got = self.compare(4,edges,[(3,1,m,()),(3,1,m,(2,))])
                self.assertEqual(got[0],expected(HI,101,[3,2],[]))
                self.assertEqual(got[1],expected(HI-1,h+3,[3,0,1],[]))

    def test_rejects_unregistered_commands_and_ids(self):
        good = graph(2,[(0,1,1,1,0)])
        for args in (("--other",),("--fewer","--fewer")):
            self.submit(good,request(0,0,1,0,()),ok=False,args=args)
        self.submit(good,request(0,0,1,7,()),ok=False)
        self.submit(graph(2,[(0,1,1<<62,1,0)]),"",ok=False)


if __name__=="__main__":
    unittest.main()
