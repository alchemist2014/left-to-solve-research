"""Exact one-phase search on networks designed to reach both late decisions.

The tuples list an edge sequence, vertex-order prefix, and any IDs fixed open.
Each other physical edge is independently allowed to be open or blocked.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
import json
from multiprocessing import get_context
from pathlib import Path

from ctp.graph import Graph
from .chain import phase_distribution, C, P, prices
from .exhaustive import distances

END = " sz990 zt5"
START = "sa893 at1 aw239 wc200 cx1 "
STEM = "sa985 at1 ab239 bc240 ct1"
TESTS = {
    "late": ("sa985 at1 ab235 bc242 ct1"+END, "st", ()),
    "twice": (STEM+" cd239 de240 et1"+END,"st",()),
    "forced": (STEM+" cd239 de240 et1 eu239 uv240 vt1"+END,"st",()),
    "new_gate": ("sa893 at1 aw239 wc200 cg1 gt1 gb20 bt5"+END,"st",()),
    "two_boundaries": ("sb800 sy800 sx800 sc800 bv10 xw10 yv10 vt120 ct10 wt20 wv220",
                       "st",()),
    "potential": (START+"xg35 gt5 sx960 gb239 bv95 vt150 sv750"+END,"st",()),
    "prefix_payment": (START+"xg35 gt5 sy750 yr1 rt149 rx208 sx960 yb40 bg120"+END,
                       "syt",(0,2,7,14,15)),
    "fourth": (START+"xt40 sy750 yr1 rt149 rx208 yb95 bv240 vt1 vd239 de240 et1 "
               "eu239 uj240 jt1"+END, "syt",(0,2,5,6,8,9,11,14,17,19,20)),
    "parallel": ("sa893 at1 at2 at3 aw239 wc200 ct1 cc9 sc925 sz990 zt5","st",()),
    "two_shortcuts": ("sa893 at1 aw239 wc20 cx1 xg20 gt160 gb120 bt50 sx750"+END,
                      "st",()),
}
CAPS = (F(995), F(999999,1000), F(1000), F(1000001,1000), F(1050))


def instance(spec, order):
    names=list(order)
    edges=[]
    for row in spec.split():
        for v in row[:2]:
            if v not in names:
                names.append(v)
        edges.append((names.index(row[0]),names.index(row[1]),int(row[2:])))
    return Graph(len(names),edges),names.index('s'),names.index('t')


def work(item):
    name,start,step=item
    spec,order,fixed=TESTS[name]
    g,s,t=instance(spec,order)
    assert all(0<=a<len(g.edges) for a in fixed)
    ids=[i for i in range(len(g.edges)) if i not in fixed]
    cnt=Counter()
    worst=F(0)
    witness=None
    for mask in range(start,1<<len(ids),step):
        cnt["assignments"]+=1
        failed=frozenset(e for i,e in enumerate(ids) if mask>>i&1)
        dt,no_route=distances(g.n,g.edges,failed)
        opt=dt[s][t]
        if opt==no_route:
            cnt["unreachable"]+=1
            continue
        delta=prices(g,s,t,failed,opt)
        known=[frozenset()]
        # Exact and unknown-budget checks with a clean history. Additional
        # one-failure histories test the initial filtration independently.
        if name in {"late","twice","fourth","parallel"}:
            known+=[frozenset([e]) for e in sorted(failed)]
        for initial in known:
            for L in CAPS:
                if initial and L!=1000:
                    continue
                for k in (None,len(failed)):
                    if k is not None and (initial or L!=1000):
                        continue
                    cnt["phases"]+=1
                    cnt["initial_history"]+=int(bool(initial))
                    cnt["terminal"]+=int(opt<=L)
                    try:
                        leaves=phase_distribution(g,s,t,failed,L,opt,k,initial,delta,cnt)
                    except Exception as exc:
                        raise RuntimeError((name,mask,L,k,initial)) from exc
                    if opt<=L:
                        extra=sum(max(C*L,x if x is not None and x<=P*L else 0)
                                  for e,x in delta.items() if e not in initial)
                        norm=sum(p*c for p,ok,c,_ in leaves)/(L+2*extra)
                        if norm>worst:
                            worst=norm
                            witness=(sorted(failed),str(L),k,sorted(initial))
    return name,cnt,worst,witness


def run(pool=None):
    groups={key:Counter() for key in TESTS}
    bounds={key:(F(0),None) for key in TESTS}
    tasks=[(key,i,8) for key in TESTS for i in range(8)]
    for name,cnt,w,witness in (map(work,tasks) if pool is None else pool.map(work,tasks)):
        groups[name].update(cnt)
        if w>bounds[name][0]:
            bounds[name]=w,witness
    total=Counter()
    for key,cnt in groups.items():
        row=TESTS[key]
        assert cnt["assignments"]==1<<(len(row[0].split())-len(row[2]))
        total.update(cnt)
    assert all(total[k]>0 for k in ("chain_1","chain_2","blocked_prefix-3",
                                    "blocked_prefix-4","blocked_forced","retry","dead_3","dead_4"))
    return dict(caps=list(map(str,CAPS)),counts=total,
                networks={k:dict(counts=cnt,network=TESTS[k],max_charge_ratio=str(bounds[k][0]),
                                  witness=bounds[k][1]) for k,cnt in groups.items()})


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs",type=int,default=1)
    cli.add_argument("--output",type=Path)
    args=cli.parse_args()
    if args.jobs==1:
        report=run()
    else:
        with ProcessPoolExecutor(args.jobs,mp_context=get_context("spawn")) as pool:
            report=run(pool)
    print(report["counts"])
    if args.output:
        args.output.write_text(json.dumps(report,sort_keys=True,indent=2)+"\n")
