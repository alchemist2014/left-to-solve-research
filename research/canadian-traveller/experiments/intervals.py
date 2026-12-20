"""Report-range experiment. See INTERVALS.md. Units are centimetres."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from multiprocessing import get_context

from ctp.fast_deadline import Problem, Source, Target
from ctp.frontier import choices
from ctp.intervals import Reports, IntervalIndex, IntervalProblem
from .advance import write_records
from .budgets import EXTRA, validate as check_frontier
from .deadlines import network, sources
from .deadline_roads import _read as read_links
from .raw import digest
from .study import LOCAL, ROOT
from .summarize import require


CAPS=(10000,25000,50000,None)
OUT=LOCAL/"intervals"
EXTRA_KEYS={"cap","base","floor","surcharge"}


def inputs():
    sites,frozen=sources(True)
    return sites,dict(info=frozen,study=digest(ROOT/"INTERVALS.md"),
                      ratio=2,extra=EXTRA,caps=list(CAPS))


def fingerprint(queries):
    """Commas separate consecutive raw IDs. A space separates reports."""
    return sha256(" ".join(",".join(map(str,q)) for q in queries).encode("ascii")).hexdigest()


def record(plan):
    return dict(checks=len(plan.queries),length=plan.length,
                digest=fingerprint(plan.queries),path=list(plan.path))


def validate(row,p=None):
    require(type(row) is dict and EXTRA_KEYS<=set(row),"missing range fields")
    check_frontier({k:v for k,v in row.items() if k not in EXTRA_KEYS})
    cap=row["cap"]
    require(cap is None or (type(cap) is int and cap>0),"invalid range")
    require(all(type(row[k]) is int and row[k]>=0 for k in EXTRA_KEYS-{"cap"}) and
            row["floor"]<=row["plans"][0]["checks"]<=row["plans"][-1]["checks"]<=row["base"]
            and row["surcharge"]<=row["mandatory"],"invalid counts")
    if row["base"]<=row["plans"][0]["checks"]+EXTRA:
        require(row["plans"][-1]["length"]==row["opt"],"missing shortest plan")
    if p is not None:
        sites=p.raw.index.roads.sites
        require(sites.get(row["s"])==p.s and sites.get(row["t"])==p.t,
                "incorrect endpoints")
        require((row["opt"],row["mandatory"],row["surcharge"],cap,row["labels"])==
                (p.D,p.raw.mandatory,p.mandatory,p.index.reports.cap,p.settled),
                "trip or range mismatch")
        require(row["floor"]==p.index.minimum[p.s]-p.mandatory and
                row["base"]==len(p.evaluate(p.base,2).queries),"invalid baseline")
        for item in row["plans"]:
            require(item==record(p.evaluate(item["path"],2)),"invalid report witness")


def analyze(p,s,t):
    plans=[record(x) for x in choices(p,2,extra=EXTRA)]
    row=dict(s=s,t=t,opt=p.D,mandatory=p.raw.mandatory,surcharge=p.mandatory,
             cap=p.index.reports.cap,base=len(p.evaluate(p.base,2).queries),
             floor=p.index.minimum[p.s]-p.mandatory,labels=p.settled,plans=plans)
    validate(row,p)
    return row


def compare_ranges(before,after):
    """Check the complete overlap of two stored budget intervals."""
    left,right=before["plans"],after["plans"]
    require((before["s"],before["t"],before["opt"],before["mandatory"])==
            (after["s"],after["t"],after["opt"],after["mandatory"]),
            "different trips")
    lo=left[0]["checks"]
    new=right[0]["checks"]
    require(new<=lo,"minimum increased with range")
    if new==0 or lo==0:
        require(new==lo and left[0]["length"]==right[0]["length"],
                "zero-budget change")
    for budget in range(lo,new+EXTRA+1):
        l=min(a["length"] for a in left if a["checks"]<=budget)
        r=min(a["length"] for a in right if a["checks"]<=budget)
        require(r<=l,"longer best route with greater range")


def validate_target(rows,sites,t):
    require(t in sites and len(sites)>1,"invalid target")
    remaining={(s,cap) for s in sites if s!=t for cap in CAPS}
    distances={}
    by_key={}
    for row in rows:
        validate(row)
        s,key=row["s"],(row["s"],row["cap"])
        require(row["t"]==t and key in remaining,"unexpected trip or range")
        remaining.remove(key)
        by_key[key]=row
        fixed=(row["opt"],row["mandatory"])
        require(distances.setdefault(s,fixed)==fixed,"inconsistent route inputs")
    require(not remaining,"missing sources or ranges")
    for s in distances:
        for a,b in zip(CAPS,CAPS[1:]):
            first,second=by_key[s,a],by_key[s,b]
            compare_ranges(first,second)
            require(all(first[k]>=second[k] for k in ("base","floor","surcharge")),
                    "increasing costs with range")
    return dict(labels=sum(a["labels"] for a in rows),
                plans=sum(len(a["plans"]) for a in rows),
                reports=sum(p["checks"] for a in rows for p in a["plans"]))


def init():
    global NET,ROADS,SITES,TREES,TABLES
    NET,ROADS,SITES,meta=network(True)
    links,source_digest=read_links(LOCAL/"raw.txt")
    require(source_digest==meta["maps"]["raw.txt"],"length data changed")
    lengths=tuple(links.cm)
    del links
    TABLES=[Reports(ROADS,lengths,cap) for cap in CAPS]
    TREES={s:Source(NET,u,compact=True) for s,u in SITES.items()}


def compute(t):
    target=Target(NET,SITES[t],SITES.values(),roads=ROADS)
    trips={s:Problem(target,TREES[s]) for s in sorted(SITES) if s!=t}
    rows=[]
    for table in TABLES:
        target_for_range=IntervalIndex(target,table)
        rows.extend(analyze(IntervalProblem(p,target_for_range),s,t) for s,p in trips.items())
    details=validate_target(rows,SITES,t)
    path=OUT/f"{t}.jsonl.gz"
    write_records(path,rows)
    return t,dict(details,digest=digest(path)),ROADS.describe()


def run(jobs):
    OUT.mkdir(parents=True,exist_ok=True)
    sites,meta=inputs()
    targets={}
    chains=None
    with ProcessPoolExecutor(jobs,initializer=init,mp_context=get_context("spawn")) as pool:
        for t,info,description in pool.map(compute,sorted(sites)):
            if chains is None:
                chains=description
            require(chains==description and str(t) not in targets,"different map or duplicate")
            targets[str(t)]=info
            print(len(targets),t,info["labels"],info["plans"],flush=True)
    require(len(targets)==61 and inputs()[1]==meta,"incomplete coverage or input drift")
    (OUT/"manifest.json").write_text(json.dumps(dict(**meta,chains=chains,targets=targets),
                                               indent=2,sort_keys=True)+"\n")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs",type=int,default=1,choices=range(1,9))
    run(cli.parse_args().jobs)
