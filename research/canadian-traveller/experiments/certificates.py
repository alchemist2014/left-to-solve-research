"""Scalable policies on the compressed map, with a separate trace audit."""
import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import json
from multiprocessing import get_context
from statistics import fmean

from ctp.certified import MODES, Plan, travel
from ctp.mandatory import Network
from ctp.directed_world import Trip
from .advance import ARMS, indicators, digest as trace_digest, write_records
from .advance_replay import records
from .directed import pairs_ok, reverse_tree
from .raw import digest
from .run_study import check_manifest, input_hashes, scenario_hashes, settings, study_inputs
from .study import ROOT, LOCAL, road_graph
from .summarize import require


def check_bound(mode,opt,cost):
    require(type(opt) is int and opt>0 and mode in MODES,"optimum or mode")
    if cost is None:
        require(mode=="local","stranding under guaranteed method")
        return
    require(type(cost) is int and cost>=opt,"below optimum")
    if mode in ("whole","optimal"):
        require(cost==opt,"violated optimality")
    if mode=="quarter":
        require(4*cost<=5*opt,"violated quarter")
    if mode=="double":
        require(cost<=2*opt,"violated double")


def python_run(net,s,t,failed,mode,plans,*,pricing=None,search_limit=128):
    w = Trip(net,s,failed)
    checks = []
    def probe(e):
        checks.append((len(w.steps),e))
        return w.check(e)
    cost = travel(net,s,t,w.local,w.step,probe if mode!="local" else None,
                  mode=mode,plans=plans,pricing=pricing,search_limit=search_limit)
    require(cost==(w.cost if w.pos==t else None),"cost mismatch")
    require(len(w.steps)<=(1+len(failed))*(net.graph.n-1),"too many steps")
    return dict(cost=cost,walked=w.cost,end=w.pos,queries=len(checks),
                stops=len({x for x,_ in w.checks}),query_visits=len({i for i,_ in checks}),
                hits=sum(e in failed for _,e in checks),found=len(failed & w.seen),
                moves=len(w.steps),digest=trace_digest(w.steps,checks))


def audit(g,s,t,closed,bad,wire,mode,*,cap_counts=None):
    """Validate disclosures in chronological order, including revisited vertices."""
    cost,steps,checks = wire
    require(mode in MODES and (mode!="local" or not checks),"query not allowed")
    require(len(steps)<=(1+len(closed))*(g.n-1),"move bound")
    x,length,seen,queries,found = s,0,set(),set(),set()
    index,locations,visits = 0,set(),set()
    local_replans,positive_stops = 0,0
    for i in range(len(steps)+1):
        seen.add(x)
        if x==t:
            require(i==len(steps),"travel after arrival")
            break
        if x in bad:
            if i and not found.issuperset(bad[x]):
                local_replans += 1
            found.update(bad[x])
        while index<len(checks) and checks[index][0]==i:
            _,e = checks[index]
            require(type(e) is int and 0<=e<len(g.u) and e not in queries,"repeat or bad link")
            require(g.u[e] not in seen and g.v[e] not in seen,"already observable")
            locations.add(x)
            visits.add(i)
            queries.add(e)
            if e in closed:
                found.add(e)
            elif index+1==len(checks) or checks[index+1][0]!=i:
                positive_stops += 1
            index += 1
        if i==len(steps):
            break
        e = steps[i]
        require(e not in closed,"blocked movement")
        x,w = g.step(x,e)
        length += w
    require(index==len(checks),"invalid query time")
    require((x==t and cost==length) or
            (mode=="local" and x!=t and cost is None),"wrong endpoint or cost")
    row = dict(cost=cost,walked=length,end=x,queries=len(checks),stops=len(locations),
               query_visits=len(visits),hits=len(queries & closed),found=len(found),
               moves=len(steps),digest=trace_digest(steps,checks))
    if cap_counts is not None:
        # Every failed search ends with one negative answer and a replan.
        # At most one successful search per visit, ending with an open answer.
        hits = row["hits"]
        require(cap_counts["searches"]==hits+positive_stops and
                len(cap_counts["plans"])==int(s!=t)+hits+local_replans,
                "inconsistent search or plan chronology")
    return row,seen,queries


def summarize(data):
    groups, result = defaultdict(list), {}
    for r in data:
        groups[r["case"]].append(r)
        for mode in MODES:
            x = r[mode]
            check_bound(mode,r["opt"],x["cost"])
            require(x["cost"] is None or x["cost"]==x["walked"],"distance mismatch")
            require(0<=x["stops"]<=x["query_visits"]<=x["queries"]
                    and 0<=x["hits"]<=min(x["queries"],x["found"]),"query accounting")
            require(mode!="local" or x["queries"]==0,"local query")
            if r["case"]=="clear":
                require(x["cost"] is not None and x["found"]==0,"clear case")
                if mode not in ("cautious","local"):
                    require(x["cost"]==r["opt"],"nonoptimal on clear network")
    for name,group in groups.items():
        opt = [r["opt"] for r in group]
        baseline = [r["baseline"] for r in group]
        arms = {}
        for mode in MODES:
            a = indicators([r[mode] for r in group],opt,baseline)
            delta = [r[mode]["queries"]-r["whole"]["queries"] for r in group]
            a.update(query_visits_mean=fmean(r[mode]["query_visits"] for r in group),
                     fewer_checks=sum(d<0 for d in delta),more_checks=sum(d>0 for d in delta),
                     same_checks=delta.count(0))
            arms[mode] = a
        result[name] = dict(pairs=len(group),arms=arms)
    return result


def shared(sites,cases,inputs):
    return dict(sites=sorted(sites),scenarios=scenario_hashes(cases),inputs=inputs,
                arms=list(MODES),protocol=digest(ROOT/"GUARANTEES.md"),count_bound=None,
                search_limit=128,gzip_mtime=0)


def save(prefix,data,sites,cases):
    pairs_ok(data,sites,cases)
    summary = summarize(data)
    for mode,r in summary["pool50"]["arms"].items():
        print(mode,r["stranded"],r["mean"],r["queries_mean"],r["zero"],flush=True)
    path = LOCAL/(prefix+".jsonl.gz")
    report = ROOT/"results"/(prefix+".json")
    write_records(path,data)
    report.write_text(json.dumps(summary,indent=2,sort_keys=True)+"\n")
    return dict(rows=len(data),logical_runs=len(data)*len(MODES),
                results=digest(path),summary=digest(report))


def init():
    global NET, FLAGS, SITES, CASES
    g,FLAGS = road_graph()
    NET = Network(g,FLAGS)
    SITES,CASES = settings()


def destination(t):
    @lru_cache(32)
    def plans(known):
        return Plan(NET,t,known)
    runs = []
    for name,failed in CASES.items():
        ideal,_ = reverse_tree(NET.graph,FLAGS,t,failed)
        for s in SITES:
            if s==t:
                continue
            require(ideal[s] is not None,"expected initially feasible benchmark")
            r = dict(case=name,s=s,t=t,opt=ideal[s])
            for mode in MODES:
                row = python_run(NET,s,t,failed,mode,plans)
                check_bound(mode,ideal[s],row["cost"])
                if row["cost"] is None:
                    require(ideal[row["end"]] is None,"false stranding")
                r[mode] = row
            runs.append(r)
    n = plans.cache_info().misses
    plans.cache_clear()
    return t,n,runs


def prior_inputs():
    sites,cases = settings()
    inputs = input_hashes()
    prior = LOCAL/"advance.jsonl.gz"
    h = digest(prior)
    ref = check_manifest(LOCAL/"advance-manifest.json",
                         dict(**study_inputs(sites,cases,inputs),view="compressed",
                              arms=list(ARMS),results=h))
    meta = dict(**shared(sites,cases,inputs),view="compressed",baseline_archive=h,
                baseline_manifest=ref)
    return sites,cases,prior,meta


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs",type=int,default=1)
    args = cli.parse_args()
    require(1<=args.jobs<=16,"jobs out of range")
    sites,cases,prior,manifest = prior_inputs()
    ref = list(records(prior))
    pairs_ok(ref,sites,cases)
    expected = {(r["case"],r["s"],r["t"]):(r["opt"],r["shortest-local"]["cost"]) for r in ref}
    del ref
    data = []
    with ProcessPoolExecutor(args.jobs,mp_context=get_context("spawn"),initializer=init) as pool:
        for i,(t,n,rows) in enumerate(pool.map(destination,sites),1):
            for r in rows:
                opt,base = expected[r["case"],r["s"],r["t"]]
                require(opt==r["opt"],"inconsistent optimum")
                r["baseline"] = base
            print(i,t,n,flush=True)
            data.extend(rows)
    require(prior_inputs()[3]==manifest,"inputs changed")
    hashes = save("certified",data,sites,cases)
    require(prior_inputs()[3]==manifest,"inputs changed during save")
    manifest.update(hashes)
    (LOCAL/"certified-manifest.json").write_text(json.dumps(manifest,indent=2,sort_keys=True)+"\n")


if __name__=="__main__":
    main()
