"""All feasible zero- and one-closure scenarios, exact dyadic expectations.

Floyd-Warshall supplies every offline and recovery distance independently
of the planner. For each positive-mass draw interval we execute its first
word, check both boundary words and sum over its entire integer width.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from itertools import combinations, permutations, product
import json
from multiprocessing import get_context
from pathlib import Path
import sys

from ctp.graph import Graph
from ctp.single import build, navigate
from ctp.sim import World, audit
from .exhaustive import distances


def table(g):
    return {f:distances(g.n,g.edges,() if f is None else (f,))
            for f in (None,*range(len(g.edges)))}


def path_record(g,s,t,path):
    u, cost, hits, vertices = s, 0, {}, [s]
    for e in path:
        a,b,w = g.edges[e]
        assert type(e) is int and e>=0 and u in (a,b) and u!=t
        hits[e] = u,cost
        u = a if u==b else b
        cost += w
        vertices.append(u)
    assert u==t and len(set(vertices))==len(vertices)
    return cost,hits,vertices


def verify(g,s,t,p,worlds):
    if not __debug__:
        raise RuntimeError("Verification requires assertions")
    counts = Counter(plans=1)
    base, inf = worlds[None]
    D = base[s][t]
    assert 0<D<inf and (p.graph,p.s,p.t)==(g,s,t)
    assert len(p.paths)==1+len(p.groups)==len(p.counts)
    assert type(p.bits) is int and p.bits>=0
    size = 1 << p.bits
    assert all(type(n) is int and n>=0 for n in p.counts)
    assert sum(p.counts)==size and p.counts[0]>0 and 0<=p.x<F(1,2)
    rows = [path_record(g,s,t,path) for path in p.paths]
    assert D==rows[0][0]
    primary = rows[0][1]
    active = {}
    for f,(u,a) in primary.items():
        d,_ = worlds[f]
        if d[s][t]<inf:
            v = F(a+d[u][t]-D-d[s][t],D)
            if v>0:
                active.setdefault(F(d[s][t]-D,D),{})[f] = v
    assert [(h.delta,h.v) for h in p.groups]==[(k,max(z.values())) for k,z in active.items()]
    covered = set()
    vertex_indices = {u:i for i,u in enumerate(rows[0][2])}
    for (delta,edges),(cost,hits,vertices) in zip(active.items(),rows[1:]):
        covered.update(edges)
        assert covered.isdisjoint(hits) and cost==(1+delta)*D
        # There is exactly one interval outside the primary. No interior
        # point lies on the primary, including for a single parallel bypass.
        outside = [i for i,e in enumerate(hits) if e not in primary]
        assert outside and outside[-1]-outside[0]+1==len(outside)
        l,r = outside[0],outside[-1]+1
        assert all(v not in vertex_indices for v in vertices[l+1:r])
        i,j = vertex_indices[vertices[l]],vertex_indices[vertices[r]]
        assert i==l and i<j and vertices[r:]==rows[0][2][j:]
    if active:
        counts["with_groups"] += 1
        counts["merged"] += any(len(a)>1 for a in active.values())
        counts["positive_root"] += p.x>0
    fixed = [F(0)] * len(rows)
    tail = F(0)
    for i in range(len(p.groups),0,-1):
        a = p.groups[i-1]
        t0 = max(tail,(p.x+a.v-a.delta)/(1+a.delta+a.v))
        fixed[i] = t0-tail
        tail = t0
    fixed[0] = 1-tail
    assert sum(w*r[0] for w,r in zip(fixed,rows))==(1+p.x)*D
    draws = []
    k = 0
    for i,n in enumerate(p.counts):
        if n:
            assert p.pick(k)==p.pick(k+n-1)==p.paths[i]
            draws.append((i,k,n))
            k += n
    assert k==size
    counts["multiple_detours"] += len(draws)>2
    for f,(d,_) in worlds.items():
        opt = d[s][t]
        if opt==inf:
            counts["infeasible"] += 1
            continue
        counts["worlds"] += 1
        closed = set() if f is None else {f}
        costs = [a if f not in hits else hits[f][1]+d[hits[f][0]][t]
                 for a,hits,_ in rows]
        if f is not None and f not in primary:
            counts["shared"] += sum(f in rows[i][1] for i,_,_ in draws)>1
        assert sum(w*c for w,c in zip(fixed,costs))<=2*opt
        total = 0
        for i,draw,n in draws:
            w = World(g,s,t,closed)
            widths = []
            def bits(b):
                widths.append(b)
                return draw
            navigate(g,s,t,w.attempt,bitsource=bits,plan=p)
            assert widths==([p.bits] if p.bits else [])
            assert audit(g,s,t,closed,w.log)==w.length==costs[i]
            path = p.paths[i]
            h = path.index(f)+1 if f in path else len(path)
            assert tuple(e for e,_ in w.log[:h])==path[:h]
            assert f in path or len(w.log)==h
            assert len(w.log)<=2*g.n-1
            counts["walks"] += 1
            total += w.length*n
        assert opt*size<=total<=2*opt*size
        assert p.x==0 or total<2*opt*size
        counts["equality"] += total==2*opt*size
    return counts


def stems(m):
    """Odd detours share physical edge 3. All m groups have positive mass."""
    D = 16*m
    edges = [(0,1,1),(0,1,1),(1,3,D-2*m),(1,2,1)]
    for i in range(1,m+1):
        u = 2*i+1
        a = D-2*m+2*i-1
        edges.extend([(u,u+1,1),(1+i%2,u+1,a+8*i-i%2)])
        if i<m:
            edges.extend([(u+1,u+2,1)]*2)
    return Graph(2*m+3,edges),0,2*m+2


def coins(k):
    D = 2**k
    return Graph(4,[(0,1,D-1),(1,3,1),(0,2,D+1),(2,3,1)]),0,3


def special():
    details = []
    for k in (3,4,5,6,16,64,257,1024,4096):
        g,s,t = coins(k)
        p = build(g,s,t)
        counts = verify(g,s,t,p,table(g))
        D = 2**k
        a = F(1,2)-F(3,2*(D-1))
        b = F(1,2)-F(1,2*(D+1))
        assert F(1,2)-F(2,D)<a<=F(1,2)-F(1,D)<=b<F(1,2)
        assert a<=F(p.counts[1],1<<p.bits)<=b and p.bits>=k
        details.append(dict(example="coins",k=k,bits=p.bits,counts=counts))
    for m in (3,4,5,8,16,32):
        g,s,t = stems(m)
        p = build(g,s,t)
        counts = verify(g,s,t,p,table(g))
        assert len(p.groups)==m and all(p.counts) and counts["shared"]>0
        for i,h in enumerate(p.groups,1):
            assert (3 in p.paths[i])==bool(i%2)
            assert h.delta==F(i,2*m) and h.v==F(12*m+4*i-4,16*m)
        details.append(dict(example="stems",m=m,bits=p.bits,counts=counts))
    return details


def work(args):
    n,alphabet,prefix = args
    links = list(combinations(range(n),2))
    totals = Counter()
    for suffix in product(alphabet,repeat=len(links)-len(prefix)):
        g = Graph(n,[(a,b,d) for (a,b),d in zip(links,prefix+suffix) if d])
        worlds = table(g)
        d,inf = worlds[None]
        totals["graphs"] += 1
        for s,t in permutations(range(n),2):
            if d[s][t]==inf:
                totals["unreachable"] += 1
                continue
            try:
                totals.update(verify(g,s,t,build(g,s,t),worlds))
            except Exception as exc:
                raise RuntimeError((g.edges,s,t)) from exc
    return totals


def collect(pool):
    rows = []
    for n,alphabet in ((4,(0,1,2,3,5,9)),(5,(0,1,7,10))):
        combined = Counter()
        tasks = [(n,alphabet,p) for p in product(alphabet,repeat=3)]
        for counts in (map(work,tasks) if pool is None else pool.map(work,tasks)):
            combined.update(counts)
        assert combined["graphs"]==len(alphabet)**(n*(n-1)//2)
        assert combined["plans"]+combined["unreachable"]==combined["graphs"]*n*(n-1)
        rows.append(dict(n=n,weights=alphabet[1:],totals=combined))
        print(rows[-1],file=sys.stderr,flush=True)
    return dict(simple=rows,special=special())


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Verification requires assertions")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs",type=int,default=1,choices=range(1,17))
    cli.add_argument("--output",type=Path)
    args = cli.parse_args()
    if args.jobs==1:
        result = collect(None)
    else:
        with ProcessPoolExecutor(args.jobs,mp_context=get_context("spawn")) as pool:
            result = collect(pool)
    text = json.dumps(result,indent=2,sort_keys=True)+"\n"
    if args.output:
        args.output.write_text(text)
    else:
        print(text,end="")
