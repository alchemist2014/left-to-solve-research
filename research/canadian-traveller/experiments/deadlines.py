"""Reproduce the exact one-closure comparison in DEADLINES.md."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from hashlib import sha256
from io import BytesIO
import json
import re
from multiprocessing import get_context

from ctp.fast_deadline import Problem, Source, Target
from ctp.graph import Graph
from ctp.mandatory import Network
from .advance import write_records
from .deadline_roads import load
from .raw import digest
from .study import ROOT, LOCAL
from .summarize import require


RATIOS = {"1":1,"1.05":F(21,20),"1.10":F(11,10),"1.25":F(5,4),
          "1.5":F(3,2),"2":2,"3":3,"arrival":None}
FROZEN = {
    "raw.txt":"1e662844c85f1a592d7b4c20fb31bfa671217f1cc1de7399623a1f310cd34f78",
    "mixed.txt":"60b5a728ae8ef4e18952b215e45fc8597bf5ba1e10b8b1426169f30032500573",
    "raw.json":"c270df901f81aae772e54479aa95b29988be76adb099adefcc1bf29004a7c1e9",
}


def sources(raw):
    data = ("raw.txt" if raw else "mixed.txt","raw.json")
    hashes = {k:digest(LOCAL/k) for k in data}
    require(all(hashes[k]==FROZEN[k] for k in data),"map or site digest mismatch")
    raw_sites = (LOCAL/"raw.json").read_bytes()
    require(sha256(raw_sites).hexdigest()==hashes["raw.json"],"site digest changed")
    keys = json.loads(raw_sites)["sites"]
    sites = {int(k):v if raw else int(k) for k,v in keys.items()}
    require(len(sites)==len(set(sites.values()))==61,"unexpected site mapping")
    return sites,dict(view="original" if raw else "compressed",maps=hashes,
                      sites=sorted(sites),ratios=list(RATIOS),
                      protocol=digest(ROOT/"DEADLINES.md"))


def network(raw):
    sites,meta = sources(raw)
    if raw:
        roads = load(LOCAL/"raw.txt",sites)
        require(roads.describe()["raw_sha256"]==meta["maps"]["raw.txt"],"roads changed")
        return roads.net,roads,roads.sites,meta
    text = (LOCAL/"mixed.txt").read_bytes()
    require(sha256(text).hexdigest()==meta["maps"]["mixed.txt"],"map changed")
    with BytesIO(text) as data:
        n,m = map(int,next(data).split())
        edges,flags = [],[]
        for line in data:
            u,v,w,f,b = map(int,line.split())
            edges.append((u,v,w))
            flags.append((f,b))
    require(len(edges)==m,"edge count mismatch")
    return Network(Graph(n,edges),flags),None,sites,meta


def record(plan):
    ids = " ".join(map(str,plan.queries)).encode("ascii")
    return dict(path=list(plan.path),checks=len(plan.queries),
                digest=sha256(ids).hexdigest(),length=plan.length)


def _count(value):
    return type(value) is int and value>=0


def check_metadata(row):
    """Test stored quantities without relying on the route solver."""
    fields = {"s","t","opt","mandatory","fallbacks","labels","base","best"}
    require(isinstance(row,dict) and set(row)==fields,"wrong trip fields")
    require(all(_count(row[k]) for k in fields-{"labels","base","best"}) and
            row["s"]!=row["t"] and row["opt"]>0,"invalid trip")
    labels = row["labels"]
    require(isinstance(labels,dict) and labels.keys()==RATIOS.keys() and
            all(map(_count,labels.values())) and labels["arrival"]==0,
            "invalid settled counts")
    for name in ("base","best"):
        group = row[name]
        require(isinstance(group,dict) and group.keys()==RATIOS.keys(),"incomplete sweep")
        prev = None
        for k,g in RATIOS.items():
            item = group[k]
            require(isinstance(item,dict) and set(item)=={"checks","path","digest","length"},
                    "wrong outcome fields")
            q,w,path,h = (item[f] for f in ("checks","length","path","digest"))
            require(_count(q) and _count(w) and type(path) is list and path and
                    all(map(_count,path)) and len(set(path))==len(path) and
                    type(h) is str and re.fullmatch("[a-f0-9]{64}",h),"invalid measurement")
            require(w>=row["opt"] and (g is None or w<=g*row["opt"]),"distance out of bounds")
            require(prev is None or (q,w)<=prev,"dominated by tighter cap")
            prev = q,w
            fixed = row["base"][k]
            if name=="base":
                require(w==row["opt"] and path==group["1"]["path"],"different fixed route")
            else:
                require((q,w)<=(fixed["checks"],fixed["length"]),"dominated by baseline")
    require(row["fallbacks"]<=len(row["base"]["1"]["path"]),"excess fallback count")


def validate(row,p):
    check_metadata(row)
    require(row["opt"]==p.D and row["mandatory"]==p.mandatory and
            row["fallbacks"]==p.fallbacks,"wrong distance or replacement counts")
    for name in ("base","best"):
        for k,g in RATIOS.items():
            item = row[name][k]
            if name=="base":
                require(tuple(item["path"])==p.base,"different fixed route")
            expected = p.evaluate(item["path"],g)
            require(record(expected)==item and len(set(expected.queries))==item["checks"],
                    "witness mismatch")
    require(row["best"]["arrival"]["checks"]==p.index.minimum[p.s]-p.mandatory,
            "arrival optimum mismatch")


def analyze(p,s,t):
    base,best,labels = {},{},{}
    for k,g in RATIOS.items():
        base[k] = record(p.evaluate(p.base,g))
        best[k] = record(p.best(g))
        labels[k] = p.settled
    row = dict(s=s,t=t,opt=p.D,mandatory=p.mandatory,fallbacks=p.fallbacks,
               base=base,best=best,labels=labels)
    validate(row,p)
    return row

def folder(raw):
    return LOCAL/("deadlines-original" if raw else "deadlines-compressed")


def init(raw):
    global NET, ROADS, SITES, TREES, OUT
    NET,ROADS,SITES,_ = network(raw)
    OUT = folder(raw)
    TREES = {s:Source(NET,u,compact=True) for s,u in SITES.items()}


def compute(t):
    index = Target(NET,SITES[t],SITES.values(),roads=ROADS)
    rows = []
    for s in sorted(SITES):
        if s!=t:
            p = Problem(index,TREES[s])
            row = analyze(p,s,t)
            require((SITES[row["s"]],SITES[row["t"]])==(p.s,p.t),"incorrect site keys")
            rows.append(row)
    path = OUT/f"{t}.jsonl.gz"
    write_records(path,rows)
    info = dict(states=index.states,cuts=len(index.boundary),digest=digest(path),
                fallbacks=sum(r["fallbacks"] for r in rows),
                labels=sum(sum(r["labels"].values()) for r in rows))
    return t,info,(None if ROADS is None else ROADS.describe())


def run(raw,jobs):
    out = folder(raw)
    out.mkdir(parents=True,exist_ok=True)
    sites,meta = sources(raw)
    targets = {}
    with ProcessPoolExecutor(jobs,initializer=init,initargs=(raw,),
                             mp_context=get_context("spawn")) as pool:
        for t,info,chains in pool.map(compute,sorted(sites)):
            targets[str(t)] = info
            if len(targets)==1:
                expected = chains
            require(chains==expected,"contraction varied by worker")
            print(meta["view"],len(targets),t,info["labels"],info["fallbacks"],flush=True)
    require(len(targets)==61 and sources(raw)[1]==meta,"incomplete coverage or input drift")
    result = dict(**meta,targets=targets,chains=expected)
    (out/"manifest.json").write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--raw",action="store_true")
    cli.add_argument("--jobs",type=int,default=1,choices=range(1,13))
    args = cli.parse_args()
    run(args.raw,args.jobs)
