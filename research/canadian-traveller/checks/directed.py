"""Exhaust the mixed four-vertex family using a second state-space solver.

Run from the package root with python3 -m checks.directed. No policy memo,
historical map data or shortest-tree labels enter the verifier's optimum.
"""
import argparse
from collections import Counter
from functools import lru_cache
from heapq import heappush, heappop
from itertools import product, combinations
import json
from pathlib import Path

from ctp.graph import Graph
from ctp.directed_world import Trip
from ctp.mandatory import Forecast, Network, route_budget, travel


def check(cond, message):
    if not cond:
        raise AssertionError(message)


def reachable(graph, flags, target, failed):
    """Reverse reachability using raw links and a fixed-point loop."""
    reach = {target}
    while True:
        count = len(reach)
        for e,(u,v,_) in enumerate(graph.edges):
            if e == failed:
                continue
            if flags[e][0] and v in reach:
                reach.add(u)
            if flags[e][1] and u in reach:
                reach.add(v)
        if len(reach) == count:
            return reach


def oracle(graph, flags, s, t, worlds):
    """Minimum clear lengths by budget. All safe walks, including revisits.

    Every branch before the first discovery is identical to some all-clear
    history. The mask records single-failure worlds still consistent with it.
    A step is allowed only when recovery after that step remains possible
    in EVERY such world, even if the failure is about to be disclosed.
    """
    n = graph.n
    count = len(graph.edges)
    incident, danger, outgoing = [0]*n, [0]*n, [[] for _ in range(n)]
    mask = 0
    for e,(u,v,w) in enumerate(graph.edges):
        bit = 1 << e
        incident[u] |= bit
        incident[v] |= bit
        if flags[e][0]:
            outgoing[u].append((v,w))
        if flags[e][1]:
            outgoing[v].append((u,w))
        if s in worlds[e] and any(flags[e]):
            mask |= bit
            for x in range(n):
                if x not in worlds[e]:
                    danger[x] |= bit
    start = (s,mask & ~incident[s],0)
    best = {start:0}
    todo = [(0,start)]
    table = [None]*(count+1)

    def offer(state, cost):
        if state not in best or best[state]>cost:
            best[state] = cost
            heappush(todo, (cost,state))

    while todo:
        d, state = heappop(todo)
        if d != best[state]:
            continue
        x, unknown, used = state
        if x == t:
            if table[used] is None:
                table[used] = d
            continue
        bits = unknown
        while bits:
            bit = bits & -bits
            offer((x,unknown-bit,used+1), d)
            bits -= bit
        for y,w in outgoing[x]:
            if not danger[y] & unknown:
                offer((y,unknown & ~incident[y],used),d+w)
    for j in range(1,len(table)):
        if table[j-1] is not None and (table[j] is None or table[j-1]<table[j]):
            table[j] = table[j-1]
    return table, len(best)


def audit_graph(g, flags, stats):
    net = Network(g, flags)
    stats["graphs"] += 1
    for t in range(g.n):
        clear = reachable(g, flags, t, None)
        worlds = [reachable(g, flags, t, e) for e in range(len(g.edges))]
        @lru_cache(None)
        def index(failed):
            return Forecast(net,t,failed)

        info = index(frozenset())
        for s in range(g.n):
            if s == t:
                continue
            check((s in clear) == info.reachable(s), "unreachable")
            if s not in clear:
                stats["unreachable"] += 1
                check(route_budget(net,s,t,g.n,forecast=info) is None, "phantom route")
                continue
            stats["pairs"] += 1
            expected = {e for e, live in enumerate(worlds) if s not in live}
            check(set(info.mandatory(s)) == expected, "mandatory links")
            frontier, states = oracle(g,flags,s,t,worlds)
            stats["oracle_states"] += states
            for b, cost in enumerate(frontier):
                path = route_budget(net,s,t,b,forecast=info)
                check((path is None)==(cost is None),"feasible budget")
                stats["budgets"] += 1
                if path is not None:
                    src, length, critical = s, 0, 0
                    for e in path:
                        u, v, w = g.edges[e]
                        check((u==src and flags[e][0]) or (v==src and flags[e][1]),
                              "budget path direction")
                        length += w
                        critical += src not in worlds[e]
                        src = v if src == u else u
                    check(src == t and length == cost,"clear distance")
                    check(0 <= critical-len(expected) <= b,"over-budget route")
            min_checks = next(i for i,x in enumerate(frontier) if x is not None)
            stats["need_"+str(min_checks)] += 1
            for penalty in (0, 2, None):
                cached = None
                for e,ok in [(None,clear)] + list(enumerate(worlds)):
                    if s not in ok or (e is not None and not any(flags[e])):
                        continue
                    trips = set() if e is None else {e}
                    w = Trip(net,s,trips)
                    good = travel(net,s,t,w.local,w.step,w.check,k=1,
                                  penalty=penalty,forecasts=index)
                    stats["walks"] += 1
                    check(good and w.pos==t, "false stranding")
                    if e is None:
                        cached = w
                        if penalty is None:
                            check(len(w.checks)==min_checks, "needless check")
                            check(w.cost==frontier[min_checks],"secondary objective")
                        else:
                            optimum=min(c+penalty*j for j,c in enumerate(frontier)
                                        if c is not None)
                            check(w.cost+penalty*len(w.checks)==optimum,"joint objective")
                    check(w.checks==cached.checks[:len(w.checks)],"query prefix")
                    if penalty is None and not min_checks:
                        local = Trip(net,s,trips)
                        check(travel(net,s,t,local.local,local.step,k=1,penalty=None,
                                     forecasts=index),"zero checks insufficient")
                        stats["local_walks"] += 1
        index.cache_clear()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args=parser.parse_args()
    results={}
    for desc, pairs in (("mixed4", list(combinations(range(4),2))),
                        ("parallel3",[(0,1),(0,1),(1,2),(1,2),(0,2)])):
        n = 1+max(v for u,v in pairs)
        g = Graph(n, [(u,v,1+i%3) for i,(u,v) in enumerate(pairs)])
        totals = Counter()
        for flags in product(((0,0),(1,0),(0,1),(1,1)), repeat=len(pairs)):
            audit_graph(g,flags,totals)
        results[desc] = dict(totals)
        print(desc,results[desc],flush=True)
    if args.output:
        args.output.write_text(json.dumps(results,indent=2,sort_keys=True)+"\n")


if __name__=="__main__":
    main()
