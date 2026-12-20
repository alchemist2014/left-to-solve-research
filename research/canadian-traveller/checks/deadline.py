"""Exhaustive one-closure policy oracle with no path-price reduction.

Explore the adaptive all-open branch. A negative observation determines
the entire world. In a still possible world the remaining travel bound
must permit perfect recovery before receiving disclosures at a new stop.
The solver retains the current vertex, known statuses and travel spend.
Queries at any stage and information-gathering walks are allowed.
"""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from heapq import heappop, heappush
from itertools import permutations, product
from math import inf
from multiprocessing import get_context
from pathlib import Path
import argparse
import json

from ctp.deadline import build, optimize_ratio, travel
from ctp.directed_world import Trip
from ctp.graph import Graph
from ctp.mandatory import Network


def graph(n, edges):
    return Network(Graph(n,[(u,v,w) for u,v,w,_ in edges]),
                   [(bits&1,bits>>1) for _,_,_,bits in edges])


def distances(net, f):
    n = net.graph.n
    d = [[inf]*n for _ in range(n)]
    for u,links in enumerate(net.out):
        d[u][u] = 0
        for v,c,e in links:
            if e!=f:
                d[u][v] = min(d[u][v],c)
    for k in range(n):
        for row in d:
            if row[k] < inf:
                for v in range(n):
                    if d[k][v] < inf:
                        row[v] = min(row[v],row[k]+d[k][v])
    return d


def maps(net):
    return {f:distances(net,f) for f in (None,*range(len(net.graph.edges)))}


class Atlas:
    def __init__(self,net,s,t,tables=None):
        self.net,self.s,self.t = net,s,t
        if tables is None:
            tables = maps(net)
        self.worlds = {f:tuple(row[t] for row in table) for f,table in tables.items()
                       if table[s][t]!=inf}
        if s==t or None not in self.worlds:
            raise ValueError("oracle requires distinct reachable terminals")
        self.incident = [sum(1<<e for v,c,e in links) for links in net.graph.adj]
        self.bits = [(f,1<<f) for f in self.worlds if f is not None]

    def _requirement(self,v,seen,spent,extra):
        req = F(1)
        for e,d in self.worlds.items():
            if e is not None and seen&(1<<e):
                continue
            if d[v]==inf:
                return inf
            req = max(req,F(spent+d[v]-extra,d[self.s]))
        return req

    def best_ratio(self,limit,extra=0):
        """For a fixed number of queries, minimize worst recovery ratio."""
        best, todo = {},[(F(1),0,self.s,self.incident[self.s],0)]
        while todo:
            ratio,d,u,seen,paid = heappop(todo)
            key = u,seen,paid
            if d>=best.get(key,inf):
                continue
            if u==self.t:
                return ratio
            best[key] = d
            if paid<limit:
                for _,bit in self.bits:
                    if not bit&seen:
                        heappush(todo,(ratio,d,u,seen|bit,paid+1))
            for v,w,_ in self.net.out[u]:
                req = self._requirement(v,seen,d+w,extra)
                if req!=inf:
                    heappush(todo,(max(ratio,req),d+w,v,seen|self.incident[v],paid))
        return None

    def best(self,ratio,extra,prices):
        """Search for cheapest query history, then shortest clear execution."""
        best, todo = {},[(0,0,self.s,self.incident[self.s])]
        bound = {e:int(ratio*d[self.s])+extra for e,d in self.worlds.items()}
        while todo:
            paid,d,u,seen = heappop(todo)
            if d>=best.get((u,seen),inf):
                continue
            if u==self.t:
                return paid,d
            best[u,seen] = d
            for e,bit in self.bits:
                if not bit&seen:
                    heappush(todo,(paid+prices[e],d,u,seen|bit))
            for v,w,_ in self.net.out[u]:
                if all(tails[v]!=inf and d+w+tails[v]<=bound[e]
                       for e,tails in self.worlds.items() if e is None or not seen&(1<<e)):
                    heappush(todo,(paid,d+w,v,seen|self.incident[v]))
        raise AssertionError("full revelation must suffice")

    def replay(self,plan,prices,counts):
        counts["plans"] += 1
        assert plan.cost==sum(prices[e] for e in plan.queries)
        for f,d in self.worlds.items():
            trip = Trip(self.net,self.s,() if f is None else (f,))
            total = travel(self.net,self.s,self.t,trip.local,trip.step,trip.check,plan=plan)
            assert trip.cost==total<=plan.ratio*d[self.s]+plan.extra
            assert trip.pos==self.t and total>=d[self.s]
            assert tuple(e for u,e in trip.checks)==plan.queries[:len(trip.checks)]
            assert all(u==self.s for u,e in trip.checks)
            if f is None:
                assert total==plan.length and tuple(trip.steps)==plan.path
                assert len(trip.checks)==len(plan.queries)
            elif f in plan.queries:
                assert total==d[self.s]
            counts["executions"] += 1

    def verify(self,counts):
        counts["pairs"] += 1
        size = len(self.net.graph.edges)
        unit = (1,)*size
        prices = tuple((0,5,1,13,2,7)[i%6] for i in range(size))
        for ratio,extra in ((1,0),(F(5,4),1),(2,0),(3,0)):
            for fees in (unit,prices):
                p = build(self.net,self.s,self.t,ratio=ratio,extra=extra,prices=fees)
                opt = self.best(ratio,extra,fees)
                assert (p.cost,p.length)==opt
                counts["price_comparisons"] += 1
                self.replay(p,fees,counts)
                if fees==prices:
                    eps = F(1,3)
                    a = build(self.net,self.s,self.t,ratio=ratio,extra=extra,
                              prices=fees,epsilon=eps)
                    assert p.cost<=a.cost<=(1+eps)*p.cost
                    counts["approximations"] += 1
                    counts["nonminimal"] += int(p.cost!=a.cost)
                    self.replay(a,fees,counts)
        for limit,extra in ((0,0),(1,0),(0,1)):
            p = optimize_ratio(self.net,self.s,self.t,limit,extra=extra)
            optimum = self.best_ratio(limit,extra)
            assert (None if p is None else p.ratio)==optimum
            counts["ratio_comparisons"] += 1
            if p is None:
                counts["no_finite_ratio"] += 1
            else:
                assert p.cost<=limit
                self.replay(p,unit,counts)


FAMILIES = {
    4: ((0,1),(0,2),(0,3),(1,2),(1,3),(2,3)),
    3: ((0,1),(0,1),(1,2),(1,2),(0,2)),
}


def batch(task):
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    n,head = task
    counts = Counter()
    slots = FAMILIES[n]
    for tail in product(range(4),repeat=len(slots)-2):
        edges = [(u,v,(3,1,7,2,5,1)[i],f)
                 for i,((u,v),f) in enumerate(zip(slots,head+tail)) if f]
        net = graph(n,edges)
        counts["networks"] += 1
        data = maps(net)
        for s,t in permutations(range(n),2):
            if data[None][s][t]==inf:
                counts["unreachable"] += 1
                continue
            try:
                Atlas(net,s,t,data).verify(counts)
            except Exception as exc:
                raise RuntimeError((edges,s,t)) from exc
    return counts


def main():
    if not __debug__:
        raise SystemExit("verification requires assertions")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs",type=int,default=1,choices=range(1,17))
    cli.add_argument("--output",type=Path)
    opts = cli.parse_args()
    tasks = [(n,prefix) for n in FAMILIES for prefix in product(range(4),repeat=2)]
    if opts.jobs==1:
        results = list(map(batch,tasks))
    else:
        with ProcessPoolExecutor(opts.jobs,mp_context=get_context("spawn")) as pool:
            results = list(pool.map(batch,tasks))
    counts = Counter()
    for data in results:
        counts.update(data)
    assert counts["networks"]==5120
    assert counts["pairs"]+counts["unreachable"]==4096*12+1024*6
    assert counts["price_comparisons"]==8*counts["pairs"]
    assert counts["ratio_comparisons"]==3*counts["pairs"]
    text = json.dumps(counts,sort_keys=True,indent=2)+"\n"
    print(text,end="")
    if opts.output:
        opts.output.write_text(text)


if __name__=="__main__":
    main()
