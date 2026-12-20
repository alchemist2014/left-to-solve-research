"""Stress cases for the phase theorem. Debt prices use exact fractions."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
import json
from multiprocessing import get_context
from pathlib import Path

from .chain_cases import TESTS, CAPS, instance
from .ordered import phase, tree_cost, C, P, prices
from .exhaustive import distances


def optional(spec, order="st"):
    rows=spec.split()
    return (spec.replace("*",""),order,tuple(i for i,r in enumerate(rows) if "*" in r))


END=" sz990 zt5"
STRICT=("sa893 at1* aw239 wc200 cx1* xt40 sy747 yr1* rt149 rx211 "
        "yb95 bv240 vt1* vd199 de200 et1* eu145 uj144 jt1*"+END)
CASES={name:(spec,order,tuple(i for i in range(len(spec.split())) if i not in fixed))
       for name,(spec,order,fixed) in TESTS.items()}
CASES.update({
    "strict": optional(STRICT,"syt"),
    "tie": optional(STRICT.replace("vd199","vd139")+" yk100 kf239 ft1*","syt"),
    "local_after_clip": optional(
        "sa893 al1* aw239 wc200 cx1* xl40 sy747 yr1* rl149 rx209 yb95 bv240 vl1* "
        "vd199 de200 el1* eu145 uj144 jl1 lh1 ht1* hf1 ft2"+END,"syt"),
    "new_decision": optional("sy985 st1000 yt1* ya246 ab1 bc246 ct1* be1 ed247 dt3"),
    "skip": optional(
        "sa844 at1* aw239 wc100* cx1 xg35 gh100 ht1* gb125 bd245 dt1 sc850 sg750"+END),
    "endpoint": optional(
        "sa844 at1* aw239 wc40* cx1 xg19 gh85 ht100* gb60 bd245 dt1 sc790 sg750 sh750"+END),
    "deep": optional(
        "sa985 at1* ab239 bc240 bc240 ct1* cd239 de240 de240 et1* ef239 fg240 fg240 "
        "gt1* gh239 hi240 hi240 it1* ij239 jk240 jk240 kt1* kl239 lm240 mt1*"+END),
})


def run_part(item):
    if not __debug__:
        raise RuntimeError("assertions required")
    name,start,step=item
    spec,order,ids=CASES[name]
    g,s,t=instance(spec,order)
    stats=Counter()
    worst=F(0)
    witness=None
    for mask in range(start,1<<len(ids),step):
        stats["assignments"]+=1
        blocked=frozenset(e for i,e in enumerate(ids) if mask>>i&1)
        dt,never=distances(g.n,g.edges,blocked)
        opt=dt[s][t]
        if opt==never:
            stats["unreachable"]+=1
            continue
        delta=prices(g,s,t,blocked,opt)
        inputs=[(cap,None,frozenset()) for cap in CAPS]
        inputs.append((F(1000),len(blocked),frozenset()))
        if name not in TESTS or name in {"late","twice","fourth","parallel"}:
            inputs.extend((F(1000),None,frozenset([e])) for e in sorted(blocked))
        for cap,k,initial in inputs:
            try:
                tree=phase(g,s,t,blocked,opt,k,initial,cap,cap,delta,stats)
            except Exception as exc:
                raise AssertionError((name,mask,cap,k,initial)) from exc
            if opt<=cap:
                stats["terminal"]+=1
                extra=sum(max(C*cap,x if x is not None and x<=P*cap else 0)
                          for e,x in delta.items() if e not in initial)
                ratio=F(tree_cost(tree),cap+2*extra)
                if ratio>worst:
                    worst=ratio
                    witness=(sorted(blocked),str(cap),k,sorted(initial))
    return stats,worst,witness

def run(pool=None):
    if not __debug__:
        raise RuntimeError("assertions required")
    tasks=[(name,i,8) for name in CASES for i in range(8)]
    parts=map(run_part,tasks) if pool is None else pool.map(run_part,tasks)
    rows={name:dict(counts=Counter(),max_ratio="0",network=v) for name,v in CASES.items()}
    total=Counter()
    for (name,_,_),(batch,worst,example) in zip(tasks,parts,strict=True):
        total.update(batch)
        row=rows[name]
        row["counts"].update(batch)
        if worst>F(row["max_ratio"]):
            row.update(max_ratio=str(worst),witness=example)
    for name,row in rows.items():
        assert row["counts"]["assignments"]==1<<len(CASES[name][2])
        assert F(row["max_ratio"])<=1
    for event in ("chain_6","blocked_prefix-4","blocked_force-2","split","retry","primary-bridge"):
        assert total[event]>0,event
    return dict(counts=total,caps=list(map(str,CAPS)),networks=rows)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs",type=int,default=1)
    cli.add_argument("--output",type=Path)
    args=cli.parse_args()
    if args.jobs==1:
        result=run()
    else:
        with ProcessPoolExecutor(args.jobs,mp_context=get_context("spawn")) as executor:
            result=run(executor)
    print(result["counts"])
    if args.output:
        args.output.write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
