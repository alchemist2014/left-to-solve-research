"""Exhaust the single-closure tradeoff against a second adaptive-policy solver."""
from collections import Counter
from heapq import heappush,heappop
from itertools import combinations,product
from argparse import ArgumentParser
import json
from pathlib import Path
from ctp.graph import Graph
from ctp.mandatory import Network,Forecast
from ctp.risk import plan
from .directed import reachable,check


def alternative(g,flags,s,t,worlds,losses,prices):
    """Use no dominators, mandatory-link identity or simple-path restriction.

    Continue on the clear branch. Every retained failure world can still reach
    t from this position. Before a free arrival observation, pay the losses of
    newly irrecoverable worlds. In a detected recoverable world the policy can
    finish without further checks. Only clear-branch distance is charged.
    """
    incidence, fatal, out = [0]*g.n, [0]*g.n, [[] for _ in range(g.n)]
    worlds_left = 0
    for e,(u,v,w) in enumerate(g.edges):
        bit = 1<<e
        if s in worlds[e] and any(flags[e]):
            worlds_left |= bit
        for x in range(g.n):
            if x not in worlds[e]:
                fatal[x] |= bit
        incidence[u] |= bit
        incidence[v] |= bit
        if flags[e][0]:
            out[u].append((v,w))
        if flags[e][1]:
            out[v].append((u,w))
    start = s, worlds_left & ~incidence[s]
    best, heap = {start:0},[(0,start)]

    def offer(v,left,d):
        node = v,left
        if node not in best or d<best[node]:
            best[node]=d
            heappush(heap,(d,node))

    while heap:
        cost,node=heappop(heap)
        if best[node]!=cost:
            continue
        x,unknown = node
        if x==t:
            return cost,len(best)
        for e,price in enumerate(prices):
            if price is not None and unknown & (1<<e):
                offer(x,unknown ^ (1<<e),cost+price)
        for y,w in out[x]:
            lost = fatal[y] & unknown
            value = sum(p for e,p in enumerate(losses) if lost & (1<<e))
            offer(y,unknown & ~(lost | incidence[y]),cost+w+value)
    raise AssertionError("clear path missing")


def audit(g,flags,stats):
    net=Network(g,flags)
    stats["graphs"]+=1
    m=len(g.edges)
    for t in range(g.n):
        info=Forecast(net,t,())
        worlds=[reachable(g,flags,t,e) for e in range(m)]
        for s in reachable(g,flags,t,None)-{t}:
            stats["pairs"]+=1
            for version in range(3):
                losses=[(2+((3*e+s+2*t)%9) if s in worlds[e] and any(flags[e]) else 0)
                        for e in range(m)]
                prices=[None]*m if version==0 else [
                    None if (version==2 and e%2) else (e+2*version+t)%5 for e in range(m)]
                value,count=alternative(g,flags,s,t,worlds,losses,prices)
                answer=plan(net,s,t,losses,prices,forecast=info)
                check(value==answer.value,"risk optimum")
                stats["objectives"]+=1
                stats["states"]+=count
                stats["query_plans"]+=bool(answer.queries)
                stats["exposed_plans"]+=bool(answer.at_risk)
                check(not set(answer.queries).intersection(answer.at_risk),"queried risk")
                for e,live in enumerate(worlds):
                    if s not in live or not any(flags[e]):
                        continue
                    x=s
                    if e not in answer.queries:
                        for move in answer.path:
                            if x in g.edges[e][:2]:
                                break
                            x=g.other(move,x)
                    check((x not in live)==(e in answer.at_risk),"risk prediction")
                    stats["failure_worlds"]+=1


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path)
    args=parser.parse_args()
    result={}
    for name,n,pairs in (("mixed4",4,list(combinations(range(4),2))),
                         ("parallel3",3,[(0,1),(0,1),(1,2),(1,2),(0,2)])):
        g=Graph(n,[(u,v,1+i%3) for i,(u,v) in enumerate(pairs)])
        stats=Counter()
        for flags in product(((0,0),(1,0),(0,1),(1,1)),repeat=len(pairs)):
            audit(g,flags,stats)
        print(name,stats,flush=True)
        result[name]=dict(stats)
    if args.output:
        args.output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")


if __name__=="__main__":
    main()
