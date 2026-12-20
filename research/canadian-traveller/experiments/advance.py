"""Directed, post-diagnostic experiment. Advance checks are hypothetical."""
import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
import csv
from functools import lru_cache
import gzip
from hashlib import sha256
import json
from multiprocessing import get_context
from statistics import fmean

from ctp.mandatory import Network, Forecast, travel
from ctp.directed_world import Trip
from .directed import pairs_ok, reverse_tree
from .raw import digest as file_digest
from .run_study import check_manifest, input_hashes, settings, study_inputs
from .study import ROOT, LOCAL, BUDGET, road_graph
from .summarize import nearest, require

MODES = {"shortest":0, "penalty":100000, "fewest":None}
ARMS = {f"{m}-{a}":(p,a=="advance") for m,p in MODES.items()
        for a in ("local","advance")}
BASE = "shortest-local"
LENGTH = {BASE:(0,False), "quarter":((1,4),False),
          "unit":((1,1),False), "four":((4,1),False)}


def digest(steps, checks):
    text = " ".join(map(str,steps))+"|"+ " ".join(f"{u},{e}" for u,e in checks)
    return sha256(text.encode("ascii")).hexdigest()


def simulate(net, s, t, failed, pen, check, forecasts=None):
    trip = Trip(net,s,failed)
    exposure = pen if isinstance(pen,tuple) else None
    ok = travel(net,s,t,trip.local,trip.step,trip.check if check else None,
                penalty=0 if exposure else pen, k=BUDGET, forecasts=forecasts,
                exposure=exposure)
    require(ok == (trip.pos==t), "wrong completion flag")
    return dict(cost=trip.cost if ok else None, walked=trip.cost, end=trip.pos,
                queries=len(trip.checks), stops=len({x for x,_ in trip.checks}),
                hits=sum(e in failed for _,e in trip.checks),
                found=len(trip.seen & failed), moves=len(trip.steps),
                digest=digest(trip.steps,trip.checks))


def write_records(path, data):
    """Keep compressed bytes independent of the path and wall clock."""
    with path.open("wb") as out, gzip.GzipFile(filename="",mode="wb",fileobj=out,
                                               compresslevel=9,mtime=0) as stream:
        for row in data:
            stream.write((json.dumps(row,separators=(",",":"))+"\n").encode("utf-8"))


def indicators(runs, optimum, baseline):
    avg = lambda data: fmean(data) if data else None
    query = [r["queries"] for r in runs]
    costs = [r["cost"] for r in runs]
    done = [(c,d) for c,d in zip(costs,optimum) if c is not None]
    ratios = [c/d for c,d in done]
    common = [(c,b,d) for c,b,d in zip(costs,baseline,optimum)
              if c is not None and b is not None]
    return dict(feasible=len(runs), finished=len(done), stranded=len(runs)-len(done),
                exact=ratios.count(1), mean=avg(ratios),
                median=nearest(ratios,50) if ratios else None,
                p95=nearest(ratios,95) if ratios else None, max=max(ratios,default=None),
                excess_km=avg([(c-d)/100000 for c,d in done]),
                queries=sum(query), queries_mean=avg(query),
                queries_p95=nearest(query,95) if query else None,
                queries_max=max(query,default=None), zero=query.count(0),
                stops_mean=avg([r["stops"] for r in runs]),
                hits=sum(r["hits"] for r in runs), pair_hits=sum(r["hits"]>0 for r in runs),
                rescued=sum(c is not None and b is None for c,b in zip(costs,baseline)),
                newly_stranded=sum(c is None and b is not None for c,b in zip(costs,baseline)),
                common=len(common), common_mean=avg([c/d for c,b,d in common]),
                common_delta_km=avg([(c-b)/100000 for c,b,d in common]),
                common_shorter=sum(c<b for c,b,d in common),
                common_equal=sum(c==b for c,b,d in common),
                common_longer=sum(c>b for c,b,d in common))


def summarize(data, arms=ARMS):
    groups, result = defaultdict(list), {}
    for r in data:
        groups[r["case"]].append(r)
    for case, group in groups.items():
        valid = [r for r in group if r["opt"] is not None]
        for r in valid:
            for key in arms:
                row = r[key]
                require(row["cost"] is None or r["opt"] <= row["cost"] == row["walked"],
                        "below optimum")
                if case == "clear":
                    require(row["cost"] is not None, "stranded in clear graph")
                    if key.startswith("shortest"):
                        require(row["cost"]==r["opt"],"clear shortest changed")
                if not arms[key][1]:
                    require(row["queries"]==row["stops"]==row["hits"]==0,"remote leak")
        opt = [r["opt"] for r in valid]
        base = [r[BASE]["cost"] for r in valid]
        result[case] = {"pairs":len(group),"disconnected":len(group)-len(valid),
                        "arms":{k:indicators([r[k] for r in valid],opt,base) for k in arms}}
    return result


def init(arms):
    global NET, FLAGS, SITES, CASES, TRIALS
    TRIALS = arms
    g, FLAGS = road_graph()
    NET = Network(g,FLAGS)
    SITES,CASES = settings()


def destination(t):
    @lru_cache(24)
    def by_blocked(known):
        return Forecast(NET,t,known)
    sample = []
    for name, failed in CASES.items():
        ideal = reverse_tree(NET.graph,FLAGS,t,failed)[0]
        for s in SITES:
            if s==t:
                continue
            row = dict(case=name,s=s,t=t,opt=ideal[s])
            if ideal[s] is not None:
                for arm,(p,check) in TRIALS.items():
                    result = simulate(NET,s,t,failed,p,check,by_blocked)
                    if result["cost"] is None:
                        require(ideal[result["end"]] is None, "false stranding")
                    row[arm] = result
            sample.append(row)
    n = by_blocked.cache_info().misses
    by_blocked.cache_clear()
    return t,n,sample


def save(data, prefix, sites, cases, arms=ARMS):
    pairs_ok(data,sites,cases)
    summary = summarize(data,arms)
    for arm in arms:
        result = summary["pool50"]["arms"][arm]
        print(arm, result["stranded"], result["queries_mean"], result["mean"])
    archive = LOCAL/(prefix+".jsonl.gz")
    report = ROOT/"results"/(prefix+".json")
    write_records(archive,data)
    report.write_text(json.dumps(summary,indent=2,sort_keys=True)+"\n")
    return dict(results=file_digest(archive),summary=file_digest(report),gzip_mtime=0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs",type=int,default=1)
    parser.add_argument("--length",action="store_true")
    args = parser.parse_args()
    arms = LENGTH if args.length else ARMS
    inputs = input_hashes()
    sites,cases = settings()
    source = LOCAL/"directed.csv"
    manifest_path = LOCAL/"directed-manifest.json"
    study = study_inputs(sites,cases,inputs)
    reference = file_digest(source)
    reference_manifest = check_manifest(manifest_path,dict(**study,view="full",
                                                           results=reference))
    with source.open() as f:
        prior = list(csv.DictReader(f))
    for r in prior:
        r["s"], r["t"] = int(r["s"]), int(r["t"])
    pairs_ok(prior,sites,cases)
    expected = {(r["case"],r["s"],r["t"]):r for r in prior}
    data = []
    with ProcessPoolExecutor(args.jobs,mp_context=get_context("spawn"),
                             initializer=init,initargs=(arms,)) as pool:
        for i,(t,n,group) in enumerate(pool.map(destination,sites),1):
            print(i,t,n,flush=True)
            for r in group:
                prev = expected[r["case"],r["s"],r["t"]]
                cost = lambda x: int(x) if x else None
                require(cost(prev["opt"])==r["opt"],"optimum changed")
                if r["opt"] is not None:
                    require(cost(prev["incident"])==r[BASE]["cost"],"baseline changed")
                    require(int(prev["incident_found"])==r[BASE]["found"],"observations changed")
            data.extend(group)
    prefix = "length" if args.length else "advance"

    def verify_inputs():
        require(input_hashes()==inputs and file_digest(source)==reference and
                file_digest(manifest_path)==reference_manifest,"advance inputs changed during run")

    verify_inputs()
    artifacts = save(data,prefix,sites,cases,arms)
    verify_inputs()
    manifest = dict(**study,**artifacts,view="compressed",arms=list(arms),rows=len(data),
                    reference=reference,reference_manifest=reference_manifest)
    (LOCAL/(prefix+"-manifest.json")).write_text(json.dumps(manifest,indent=2,sort_keys=True)+"\n")


if __name__=="__main__":
    main()
