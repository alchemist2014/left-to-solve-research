"""Fixed-cap attacks on the orientation-aware traveller.

Every listed potential failure is toggled independently. Expand the entire
coin tree including validation. For adjacent caps, carry all observations
from the preceding cap to the terminal cap and check the joint price list.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from functools import lru_cache
import json
from multiprocessing import get_context
from pathlib import Path

from .chain_cases import CAPS, instance
from .exhaustive import distances
from .ordered_cases import CASES as OLD, STRICT, optional
from .oriented import P, R, endpoints, phase, sequence, terminal


GATE=("sw8335 wt1* wx1610* sx8800 xv100* vt1000 sa7200 av400 ab50* bv380 bu1460 ux50")
VALIDATION="gt5 xg5* zg2 xu175 uw703 wn40* ns40* sx980 sz990"
DIRECTED=("sa844 at1* aw239 wx50 xy150 ym30 mt5* sx750 sm950 st1100 "
          "sb860 by1* bf200 fm100")
INTACT=("sw8335 wt1* wx1610* sx8890 sd7480 dg10* dr840* dr2000 so8000 gr1050 "
        "go10 ov10* ou1610* uv1600 vx10 rh10 ht10* ht20* ht1100 vo2700*")
NEW={
    "validation":optional(VALIDATION),
    "long_validation":optional(VALIDATION.replace("uw703 wn40* ns40*", "uw505 wn140* ns138*")),
    "unrelated":optional("gt5 xg5* zg2 rt5 wr238 wb3* bu260 ux175 sx980 sz990 sw520*"),
    "turn":optional(GATE),
    "goal":optional(GATE.replace("bv380","bv1300*")+" bt1250* bt1350"),
    "retry":optional("sw8335 wt1* wx1610* sx8800 xv100* vo1000 sa7200 av400 "
                     "ab50* bv1300 bu1460 ux50 bo1150 oh10 ht20* ht30"),
    "intact":optional(INTACT),
    "damaged":optional("sw8335 wt1* wx1610* sx8890 so8000 gr850 go10 ov10* ou10* uv1600* "
                       "vx10 rh10 ht10* ht1200 su7480"),
    "outer":optional(DIRECTED),
    "threshold":optional(DIRECTED.replace("sx750","sx751")),
    "second":optional("sa844 at1* aw239 wc100 cx1 xg35 gt5* sx900 sg950 st1100 sy940 yg3"),
    "two_marks":optional(STRICT.replace("vd199 de200","vd100 de66")
                         .replace("eu145 uj144","eu130 uj119"),"syt"),
    "latest":optional(STRICT.replace("bv240","bv75").replace("vd199 de200","vd100 de149")
                      +" yt200","syt"),
    "moving":optional("sx800 xt100* xy100 yt200"),
    "new_price":optional("sx985 su870 sv870 sw993 st996 xt1* xu130 uy124 yt1* yv130* vw124 wt1*")
}
CASES={**OLD,**NEW}
MULTIPLIER={key:10 for key in ("turn","goal","retry","intact","damaged")}


def run_part(job):
    if not __debug__:
        raise RuntimeError("assertions required")
    name,start,step=job
    spec,order,ids=CASES[name]
    g,s,t=instance(spec,order)
    assert len(set(ids))==len(ids) and all(0<=i<len(g.edges) for i in ids)
    stats=Counter()
    worst=F(0)
    witness=None
    for mask in range(start,1<<len(ids),step):
        stats["assignments"]+=1
        closed=frozenset(e for i,e in enumerate(ids) if mask>>i&1)
        dt,never=distances(g.n,g.edges,closed)
        opt=dt[s][t]
        if opt==never:
            stats["unreachable"]+=1
            continue
        xy=endpoints(g,s,closed)
        initials=[frozenset()]
        if name in NEW or name in {"late","twice","fourth","parallel","strict","skip"}:
            initials.extend(frozenset((e,)) for e in sorted(closed))
        for initial in initials:
            d=distances(g.n,g.edges,initial)[0][s][t]
            for base in ((F(1000),) if initial else CAPS):
                cap=base*MULTIPLIER.get(name,1)
                if not P*cap<d<=cap:
                    stats["outside_range"]+=1
                    continue
                for public in (False,True):
                    try:
                        ratio=certify(g,s,t,closed,initial,cap,opt,public,xy,stats,name in NEW)
                    except Exception as exc:
                        raise AssertionError((name,mask,initial,cap,public)) from exc
                    if ratio>worst:
                        worst=ratio
                        witness=(sorted(closed), sorted(initial), str(cap), public)
    return stats,worst,witness


def certify(g,s,t,closed,initial,cap,opt,public,xy,stats,replay):
    if not __debug__:
        raise RuntimeError("assertions required")
    stats["starts"]+=1

    @lru_cache(None)
    def follow(known):
        next_cap=R*cap
        assert cap<distances(g.n,g.edges,known)[0][s][t]<=opt<=next_cap
        answer=phase(g,s,t,closed,opt,known,next_cap,next_cap,stats,public,replay=replay)
        assert answer[0]==answer[1]<=terminal(next_cap,opt,xy,known,public)
        stats["followed"]+=1
        return answer

    paired=cap<opt<=R*cap
    try:
        low,high=phase(g,s,t,closed,opt,initial,cap,cap,stats,public,
                       follow if paired else None,replay)
    finally:
        follow.cache_clear()
    assert low==high
    if cap>=opt:
        budget=terminal(cap,opt,xy,initial,public)
        stats["terminal"]+=1
    elif paired:
        unknown={e:pair for e,pair in xy.items() if e not in initial}
        budget=sequence(R*cap,opt,unknown,public)
        stats["paired"]+=1
    else:
        stats["earlier"]+=1
        return F(0)
    assert opt<=high<=budget,(opt,high,budget)
    return F(high,budget)


def run(pool=None):
    if not __debug__:
        raise RuntimeError("assertions required")
    tasks=[(name,i,8) for name in CASES for i in range(8)]
    results=map(run_part,tasks) if pool is None else pool.map(run_part,tasks)
    total=Counter()
    data={key:dict(network=spec,multiplier=MULTIPLIER.get(key,1),
                   counts=Counter(),max_ratio="0") for key,spec in CASES.items()}
    for (name,_,_),(counts,worst,witness) in zip(tasks,results,strict=True):
        total.update(counts)
        data[name]["counts"].update(counts)
        if worst>F(data[name]["max_ratio"]):
            data[name].update(max_ratio=str(worst),witness=witness)
    for name,row in data.items():
        counts=row["counts"]
        assert counts["assignments"]==1<<len(CASES[name][2]) and counts["starts"]>0
        assert counts["varying_nodes"]==0 and F(row["max_ratio"])<=1
        assert counts["terminal"]+counts["paired"]+counts["earlier"]==counts["starts"]
        assert counts["starts"]+counts["followed"]==counts["phases"]
        if name in NEW:
            assert counts["endpoint_replays"]==counts["walks"]
    for event in ("chain_6","blocked_force-2","order_inner","order_outer","order_neutral",
                  "split","shortcut","retry","blocked_validation","validate","retrace",
                  "blocked_port","blocked_attachment","search_2","blocked_search","followed"):
        assert total[event]>0,event
    return dict(counts=total,base_caps=list(map(str,CAPS)),networks=data)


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
    print(report["counts"],flush=True)
    if args.output:
        args.output.write_text(json.dumps(report,sort_keys=True,indent=2)+"\n")
