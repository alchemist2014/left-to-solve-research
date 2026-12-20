"""Compute one-closure clear-distance choices for BUDGETS.md."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
from multiprocessing import get_context
import re

from ctp.fast_deadline import Problem, Source, Target
from ctp.frontier import choices
from .advance import write_records
from .deadlines import network, record, sources
from .raw import digest
from .study import LOCAL, ROOT
from .summarize import require


EXTRA = 20


def inputs(raw):
    sites,info = sources(raw)
    return sites,dict(study=digest(ROOT/"BUDGETS.md"),info=info,extra=EXTRA,ratio=2)


def folder(raw):
    return LOCAL/("budgets-original" if raw else "budgets-compressed")


def validate(row,p=None):
    fields = {"s","t","opt","mandatory","labels","plans"}
    require(isinstance(row,dict) and set(row)==fields and
            all(type(row[k]) is int and row[k]>=0 for k in fields-{"plans"}) and
            row["s"]!=row["t"] and row["opt"]>0 and row["labels"]>0,
            "invalid trip")
    plans = row["plans"]
    require(type(plans) is list and 1<=len(plans)<=EXTRA+1,"wrong plan count")
    if p is not None:
        require(p.D==row["opt"] and p.mandatory==row["mandatory"] and row["labels"]==p.settled,
                "different trip counts")
    prev = None
    for item in plans:
        require(isinstance(item,dict) and set(item)=={"checks","length","path","digest"},
                "wrong plan keys")
        q,w,path,h = (item[k] for k in ("checks","length","path","digest"))
        require(type(q) is int and q>=0 and type(w) is int and row["opt"]<=w<=2*row["opt"]
                and type(path) is list and path and all(type(e) is int and e>=0 for e in path)
                and type(h) is str and re.fullmatch("[a-f0-9]{64}",h),"invalid plan")
        require(prev is None or (prev[0]<q<=plans[0]["checks"]+EXTRA and w<prev[1]),
                "nonmonotone or out-of-range frontier")
        prev = q,w
        if p is not None:
            expected = p.evaluate(path,2)
            require(record(expected)==item and len(set(expected.queries))==q,
                    "inconsistent path")


def analyze(p,s,t):
    plans = [record(x) for x in choices(p,2,extra=EXTRA)]
    row = dict(s=s,t=t,opt=p.D,mandatory=p.mandatory,labels=p.settled,plans=plans)
    validate(row,p)
    return row


def init(raw):
    global NET, ROADS, SITES, TREES, OUT
    NET,ROADS,SITES,_ = network(raw)
    TREES = {s:Source(NET,u,compact=True) for s,u in SITES.items()}
    OUT = folder(raw)


def compute(t):
    index = Target(NET,SITES[t],SITES.values(),roads=ROADS)
    rows = [analyze(Problem(index,TREES[s]),s,t) for s in sorted(SITES) if s!=t]
    path = OUT/f"{t}.jsonl.gz"
    write_records(path,rows)
    return t,dict(digest=digest(path),plans=sum(len(r["plans"]) for r in rows),
                  labels=sum(r["labels"] for r in rows))


def run(raw,jobs):
    out = folder(raw)
    out.mkdir(parents=True,exist_ok=True)
    sites,meta = inputs(raw)
    targets = {}
    with ProcessPoolExecutor(jobs,initializer=init,initargs=(raw,),
                             mp_context=get_context("spawn")) as pool:
        for t,info in pool.map(compute,sorted(sites)):
            targets[str(t)] = info
            print(meta["info"]["view"],len(targets),t,info["labels"],info["plans"],flush=True)
    require(len(targets)==61 and inputs(raw)[1]==meta,"incomplete coverage or input drift")
    (out/"manifest.json").write_text(json.dumps(dict(**meta,targets=targets),
                                                indent=2,sort_keys=True)+"\n")


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--raw",action="store_true")
    cli.add_argument("--jobs",type=int,default=1,choices=range(1,13))
    args = cli.parse_args()
    run(args.raw,args.jobs)
