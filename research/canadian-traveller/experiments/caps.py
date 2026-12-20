"""Distance-capped policies on both maps. See DISTANCE_CAPS.md."""
import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import lru_cache
import gzip
from hashlib import sha256
import io
import json
from multiprocessing import get_context
import re

from ctp.capped import SCALES, travel
from ctp.certified import Plan
from ctp.directed_world import Trip
from ctp.mandatory import Network
from .advance import digest as trace_digest, write_records
from .directed import pairs_ok, reverse_tree
from .fewer import controls, key
from .raw import digest
from .study import LOCAL, ROOT, road_graph
from .summarize import require


CODES = {
    "flexible":dict(cap=None),
    "cap125":dict(cap=Fraction(5,4)),
    "cap150":dict(cap=Fraction(3,2)),
    "cap200":dict(cap=2),
    "cap300":dict(cap=3),
    "cap350":dict(cap=Fraction(7,2)),
    "tight":dict(cap=2,soft=Fraction(23,20)),
    "loose":dict(cap=2,soft=Fraction(27,20)),
    "basic":dict(cap=2,scales=(1,))
}
ARMS = tuple(CODES)
PYTHON = LOCAL/"caps-python.jsonl.gz"
PYMETA = LOCAL/"caps-python-manifest.json"
PRIOR = ("s","t","case","opt","baseline")
COUNTS = ("queries","stops","query_visits","found","hits","moves",
          "searches","cutoffs","planned")


def parse(line,job):
    """Check boundaries before using a length or indexing the trace."""
    a = list(map(int,line.split()))
    require(len(a)>=8 and a[0]==job and a[1]>0 and 0<=a[2]<=len(a)-8,"bad trace")
    k = 3+a[2]
    j = k+1+2*a[k]
    require(a[k]>=0 and j+4<=len(a),"invalid query sequence")
    searches,cutoffs,planned,n = a[j:j+4]
    require(n>=1 and j+4+n==len(a),"invalid plan sequence")
    return ((a[1],a[3:k],list(zip(a[k+1:j:2],a[k+2:j:2]))),
            dict(searches=searches,cutoffs=cutoffs,planned=planned,plans=a[j+4:]))


def read_hashed(path,expected):
    blob = path.read_bytes()
    require(sha256(blob).hexdigest()==expected,"archive digest")
    with gzip.GzipFile(fileobj=io.BytesIO(blob)) as data:
        for line in data:
            yield json.loads(line)


def parse_receipt(meta,count):
    n = meta.get("physical_calls")
    require(type(meta.get("logical_runs")) is int and meta["logical_runs"]==count
            and type(n) is int and 0<n<=count,"call count")
    if "scenarios" in meta:
        require(n*len(meta["scenarios"])>=count,"too few executions to cover every pair")
    return n


def validate(p,name,end,opt,case):
    options = CODES[name]
    cap = options["cap"]
    require(type(opt) is int and opt>0 and
            all(type(p[k]) is int for k in ("cost","walked","end")) and
            p["walked"]==p["cost"]>=opt and p["end"]==end,"invalid arrival")
    require(cap is None or p["cost"]<=opt*cap,"hard limit violated")
    require(all(type(p[k]) is int and p[k]>=0 for k in COUNTS),"invalid counts")
    require(p["moves"]>0 and p["stops"]<=p["query_visits"]<=p["searches"]<=p["queries"]
            and bool(p["queries"])==bool(p["stops"]) and p["query_visits"]<=p["moves"]
            and p["searches"]<=p["hits"]+p["query_visits"]
            and p["hits"]<=min(p["found"],p["searches"])
            and p["cutoffs"]<=p["planned"]<=p["searches"],"invalid query accounting")
    require(p["hits"]+1<=len(p["plans"])<=min(p["found"]+1,p["hits"]+p["moves"]) and
            all(type(x) is int and x in options.get("scales",SCALES)
                for x in p["plans"]),"planning chronology")
    require(re.fullmatch("[a-f0-9]{64}",p["digest"]),"invalid trace digest")
    if case=="clear":
        require(p["found"]==0 and p["cost"]<=opt*options.get("soft",Fraction(5,4))
                and (name!="basic" or p["cost"]==opt),"inconsistent clear result")


def subject(net,s,t,closed,name,plans):
    trip = Trip(net,s,closed)
    queries,stats = [],{}
    def check(e):
        queries.append((len(trip.steps),e))
        return trip.check(e)
    cost = travel(net,s,t,trip.local,trip.step,check,plans=plans,stats=stats,**CODES[name])
    require(len(trip.steps)<=(net.graph.n-1)*(len(closed)+1),"travel bound")
    r = dict(cost=cost,walked=trip.cost,end=trip.pos,queries=len(queries),
             stops=len({x for x,_ in trip.checks}),query_visits=len({i for i,_ in queries}),
             hits=sum(e in closed for _,e in queries),found=len(closed & trip.seen),
             moves=len(trip.steps),digest=trace_digest(trip.steps,queries),**stats)
    return r,trip.seen


def candidate(pool,closed):
    return next((r for old,seen,r in pool if seen.isdisjoint(old^closed)),None)


def inputs(raw):
    source,path,prior,meta = controls(raw)
    del meta["pilot"]
    meta.update(protocol=digest(ROOT/"DISTANCE_CAPS.md"),arms=list(ARMS),
                logical_runs=meta["rows"]*len(ARMS))
    return source,path,prior,meta


def init(sites,cases):
    global NET, FLAGS, SITES, CASES
    g,FLAGS = road_graph()
    NET = Network(g,FLAGS)
    SITES,CASES = sites,cases


def compute_target(t):
    @lru_cache(16)
    def plans(known):
        return Plan(NET,t,known)

    rows,calls = [],0
    lookup = {}
    for name,closed in CASES.items():
        opt,_ = reverse_tree(NET.graph,FLAGS,t,closed)
        lookup[name] = {s:opt[s] for s in SITES}
    for s in SITES:
        if s==t:
            continue
        pools = defaultdict(list)
        for case,closed in sorted(CASES.items()):
            row = dict(s=s,t=t,case=case,opt=lookup[case][s])
            for name in ARMS:
                history = pools[name]
                entry = candidate(history,closed)
                if entry is None:
                    calls += 1
                    entry,seen = subject(NET,s,t,closed,name,plans)
                    history.append((closed,seen,entry))
                validate(entry,name,t,row["opt"],case)
                row[name] = entry
            rows.append(row)
    plans.cache_clear()
    return t,calls,rows


def reference(source,prior,meta):
    data = [{k:r[k] for k in PRIOR} for r in read_hashed(prior,meta["reference"])]
    pairs_ok(data,source["sites"],source["cases"])
    return {key(r):r for r in data}


def calculate(jobs):
    source,_,prior,meta = inputs(False)
    ref = reference(source,prior,meta)
    calls,items = 0,[]
    with ProcessPoolExecutor(jobs,mp_context=get_context("spawn"),initializer=init,
                             initargs=(meta["sites"],source["cases"])) as pool:
        for i,(t,nruns,group) in enumerate(pool.map(compute_target,meta["sites"]),1):
            for row in group:
                old = ref.pop(key(row))
                require(old["opt"]==row["opt"],"different informed optimum")
                row["baseline"] = old["baseline"]
            items.extend(group)
            calls += nruns
            print(i,t,calls,flush=True)
    require(not ref and inputs(False)[3]==meta,"incomplete inputs or table drift")
    pairs_ok(items,meta["sites"],source["cases"])
    write_records(PYTHON,items)
    result = dict(**meta,physical_calls=calls,results=digest(PYTHON))
    parse_receipt(result,meta["logical_runs"])
    PYMETA.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")


def candidate_hashes(meta):
    data = PYMETA.read_bytes()
    doc = json.loads(data)
    result = digest(PYTHON)
    expected = dict(**meta,physical_calls=parse_receipt(doc,meta["logical_runs"]),results=result)
    require(doc==expected,"incorrect candidate manifest")
    return result,sha256(data).hexdigest()


def check_row(r,ref,end):
    require(all(r[k]==ref[k] for k in PRIOR),"wrong pair, optimum or baseline")
    for name in ARMS:
        validate(r[name],name,end,ref["opt"],ref["case"])


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs",type=int,default=1)
    args = cli.parse_args()
    require(1<=args.jobs<=16,"invalid job count")
    calculate(args.jobs)
