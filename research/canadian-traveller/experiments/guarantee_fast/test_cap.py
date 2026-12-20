"""Trace, search budget, integer and cross-language checks for --cap."""
from fractions import Fraction
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory
import unittest

from ctp.directed_world import Trip
from ctp.graph import Graph
from ctp.mandatory import Network
from experiments.guarantee_fast.test_runner import RUNNER, HI, expected, graph, request


def result(i,cost,steps,queries,plans,searches=0,cutoffs=0,planned=0):
    extra = (searches,cutoffs,planned,len(plans),*plans)
    return expected(i,cost,steps,queries)+" "+" ".join(map(str,extra))


def reference(i,net,s,t,code,closed):
    from ctp.capped import travel

    cap = (None,Fraction(5,4),Fraction(3,2),2,3,Fraction(7,2),2,2,2)[code]
    soft = Fraction({6:23,7:27}.get(code,25),20)
    scales = (1,) if code==8 else (1,2,3,8,16)
    trip = Trip(net,s,closed)
    stats,checks = {},[]

    def query(e):
        checks.append((len(trip.steps),e))
        return trip.check(e)

    cost = travel(net,s,t,trip.local,trip.step,query,
                  cap=cap,soft=soft,scales=scales,stats=stats)
    if (trip.pos,trip.cost)!=(t,cost):
        raise AssertionError("reference travel mismatch")
    return result(i,cost,trip.steps,checks,stats["plans"],stats["searches"],
                  stats["cutoffs"],stats["planned"])


class Capped(unittest.TestCase):
    def submit(self,n,edges,cases,args=("--cap",),ok=True):
        if RUNNER is None or not RUNNER.is_file():
            raise FileNotFoundError("Set CTP_GUARANTEE_RUNNER to the compiled runner")
        with TemporaryDirectory() as folder:
            path = Path(folder)/"links.txt"
            path.write_text(graph(n,edges))
            rows = "".join(request(HI-i,*c) for i,c in enumerate(cases))
            run = subprocess.run([RUNNER,path,*args],input=rows,capture_output=True,
                                 text=True,timeout=60)
        if ok:
            self.assertEqual(run.returncode,0,run.stderr)
            self.assertEqual(run.stderr,"")
        else:
            self.assertNotEqual(run.returncode,0)
            self.assertTrue(run.stderr)
            self.assertEqual(run.stdout,"")
        return run.stdout.splitlines()

    def compare(self,n,edges,cases):
        net = Network(Graph(n,[e[:3] for e in edges]),[e[3:] for e in edges])
        lines = self.submit(n,edges,cases)
        self.assertEqual(len(lines),len(cases))
        for i,c in enumerate(cases):
            self.assertEqual(lines[i],reference(HI-i,net,*c),(i,c,edges))

    def test_wire_modes_and_trivial_requests(self):
        edges = [(0,1,17,1,0)]
        cases = [(0,1,m,()) for m in range(9)]+[(0,0,0,(0,)),(1,0,8,())]
        answers = [result(HI-m,17,[0],[],[1 if m==8 else 16]) for m in range(9)]
        answers += [result(HI-9,0,[],[],[]),result(HI-10,-1,[],[],[])]
        self.assertEqual(self.submit(2,edges,cases),answers)
        self.submit(2,edges,[(0,1,9,())],ok=False)
        self.submit(2,edges,cases,("--fewer","--cap"),ok=False)
        for args in ((),("--fewer",)):
            self.assertEqual(self.submit(2,edges,cases[:1],args),[expected(HI,17,[0],[])])
            self.submit(2,edges,[cases[7]],args,ok=False)

    def test_twinned_paths_boundary_and_failed_query(self):
        edges = [(a,b,1,1,1) for a,b in ((0,1),(1,2),(2,3),(3,4),
                                          (0,5),(5,6),(6,7),(7,4))]
        cases = [(0,4,m,()) for m in range(9)]
        cases += [(0,4,1,(3,)),(0,4,3,(3,)),(0,4,3,(0,))]
        answers = []
        for m,step in enumerate((3,0,1,2,3,3,2,2,2)):
            qs = [(step,e) for e in range(step+1,4)]
            answers.append(result(HI-m,4,[0,1,2,3],qs,[1 if m==8 else 16],int(bool(qs))))
        # Remote failure leaves the traveller in place. With cap 2 the
        # return trip consumes exactly the residual allowance.
        answers += [result(HI-9,4,[4,5,6,7],[(0,1),(0,2),(0,3)],[16,16],1),
                    result(HI-10,8,[0,1,1,0,4,5,6,7],[(2,3)],[16,16],1),
                    result(HI-11,4,[4,5,6,7],[],[16])]
        self.assertEqual(self.submit(8,edges,cases),answers)

    def test_scale_selection_and_wide_products(self):
        # At price 3, a tied reversible direct link wins on the first
        # relaxation from the destination. Price 2 still takes the detour.
        for multiple in (1,((1<<62)-1)//23):
            for direct,choice in ((12,16),(13,3)):
                edges = [(0,1,9*multiple,1,1),(1,2,multiple,1,0),
                         (0,2,direct*multiple,1,1)]
                cases = [(0,2,m,()) for m in (3,6,7,8)]+[(0,2,6,(1,))]
                got = self.submit(3,edges,cases)
                tight = 2 if direct==12 else 3
                for i,scale in enumerate((choice,tight,16,1)):
                    if scale==16:
                        want = result(HI-i,direct*multiple,[2],[],[16])
                    else:
                        want = result(HI-i,10*multiple,[0,1],[(0,1)],[scale],1)
                    self.assertEqual(got[i],want)
                self.assertEqual(got[4],result(HI-4,direct*multiple,[2],[(0,1)],[tight,16],1))
        huge = (1<<62)-1
        self.assertEqual(self.submit(2,[(0,1,huge,1,0)],[(0,1,5,())]),
                         [result(HI,huge,[0],[],[16])])

    def test_last_settlement_and_pruning(self):
        # A stale entry for 3 and two pruned leaves precede the contact.
        # All k live leaves settle after 3 but before the cost-5 link.
        for k in (65533,65534):
            edges = [(0,1,1,1,0),(1,2,5,1,0),(0,2,9,1,0),
                     (1,3,2,1,0),(1,3,1,1,0),(3,2,3,1,0),
                     (1,4,2,1,0),(1,5,2,1,0),(5,2,99,1,0)]
            edges.extend((1,i+6,2,1,0) for i in range(k))
            edges.extend((i+6,2,3,1,0) for i in range(k))
            if k==65533:
                want = result(HI,5,[0,4,5],[(0,1),(1,5)],[16],2)
            else:
                want = result(HI,5,[0,4,5],[(0,4),(0,5)],[16],1,1,1)
            self.assertEqual(self.submit(k+6,edges,[(0,2,3,())]),[want])

    def test_python_parity_mixed_parallel_multigraphs(self):
        rng = Random(76734)
        for n in (4,8,21,160):
            # A cycle remains usable. Other links can fail arbitrarily.
            edges = [(u,(u+1)%n,rng.randrange(1,10),1,rng.randrange(2)) for u in range(n)]
            for _ in range(3*n):
                edges.append((rng.randrange(n),rng.randrange(n),rng.choice((1,2,4,19)),
                              rng.randrange(2),rng.randrange(2)))
            cases = []
            for _ in range(36):
                s,t = rng.randrange(n),rng.randrange(n)
                closed = tuple(rng.sample(range(n,4*n),rng.randrange(2*n)))
                cases.extend((s,t,m,closed) for m in range(9))
            self.compare(n,edges,cases+cases[:18])

    def test_python_parity_eviction_and_return_to_clear(self):
        n = 194
        heads = (1,2,3,67,68,69,130,131,132)
        edges = [(0,i,1,1,1) for i in heads]
        edges.extend((i,n-1,i+1,1,0) for i in heads)
        edges.append((0,n-1,1000,1,0))
        cases = [(0,n-1,mask%9,tuple(i for i in range(9) if mask>>i&1))
                 for mask in (*range(512),1,510,0,300,5)]
        self.compare(n,edges,cases)


if __name__=="__main__":
    unittest.main()
