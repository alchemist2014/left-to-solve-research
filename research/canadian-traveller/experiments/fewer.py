"""Predeclared, paired follow-up. Run Python first, then the two C++ replays."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import json
from multiprocessing import get_context
from pathlib import Path

from ctp.certified import PRICES, Plan
from ctp.mandatory import Network
from .advance import write_records
from .advance_replay import compressed, raw_mapping, records
from .certificates import python_run, check_bound
from .certificate_replay import batches, check_inputs, replay, validate_sources
from .continuation_table import load as check_prior
from .directed import pairs_ok, reverse_tree
from .raw import digest
from .run_study import check_manifest, input_hashes, settings, scenario_hashes
from .study import ROOT, LOCAL, road_graph, rows
from .summarize import require


PILOT = (26624,24009,30103,1306,59869,51048,51490,51506,50955,20949)
LIMIT = 65536
PYTHON = LOCAL/"fewer-python.jsonl.gz"
PYMETA = LOCAL/"fewer-python-manifest.json"


def pilot_nodes(points):
    ordered = sorted((float(r["lon"]),float(r["lat"]),r["city"],int(r["node"]))
                     for r in points)
    return tuple(dict.fromkeys(x[-1] for x in ordered))[3::6]


def wide_run(net,s,t,closed,name,plans):
    return python_run(net,s,t,closed,"safe",plans,pricing=name,search_limit=LIMIT)


def validate_runs(r,ref,end):
    require(all(r[k]==ref[k] for k in ("s","t","case","opt","baseline")),
            "prior record mismatch")
    for name in PRICES:
        p = r[name]
        check_bound("safe",r["opt"],p["cost"])
        require(p["walked"]==p["cost"] and p["end"]==end,"invalid completion")
        require(0<=p["stops"]<=p["query_visits"]<=p["queries"] and
                0<=p["hits"]<=min(p["found"],p["queries"]),"invalid check accounting")
        if r["case"]=="clear":
            require(p["found"]==0 and (name!="plain" or p["cost"]==r["opt"]),
                    "unexpected clear result")


def setup():
    global NET, FLAGS, SITES, CASES
    g,FLAGS = road_graph()
    NET = Network(g,FLAGS)
    SITES,CASES = settings()


def destination(t):
    @lru_cache(24)
    def plans(failed):
        return Plan(NET,t,failed)

    data = []
    for case,closed in CASES.items():
        opt,_ = reverse_tree(NET.graph,FLAGS,t,closed)
        for s in SITES:
            if s==t:
                continue
            row = dict(s=s,t=t,case=case,opt=opt[s])
            for key in PRICES:
                row[key] = wide_run(NET,s,t,closed,key,plans)
            data.append(row)
    misses = plans.cache_info().misses
    plans.cache_clear()
    return t,misses,data


def controls(raw):
    # Both references are bound to the previously audited pair records.
    check_prior()
    sites,cases = settings()
    require(len(sites)==61 and len(cases)==11 and pilot_nodes(rows("hospitals"))==PILOT
            and set(PILOT)<=set(sites),"changed pilot or site universe")
    path = LOCAL/("raw.txt" if raw else "mixed.txt")
    if raw:
        source,mapping = raw_mapping(LOCAL)
        prior,receipt = LOCAL/"certified-original.jsonl.gz",LOCAL/"certified-original"/"manifest.json"
    else:
        source,mapping = compressed(path),None
        prior,receipt = LOCAL/"certified.jsonl.gz",LOCAL/"certified-manifest.json"
    validate_sources(source,sites,cases)
    require(digest(path)==source["road"],"wrong graph")
    nrows = len(sites)*(len(sites)-1)*len(cases)
    meta = dict(protocol=digest(ROOT/"FEWER_CHECKS.md"),view="original" if raw else "compressed",
                graph=source["road"],mapping=mapping,inputs=input_hashes(),reference=digest(prior),
                reference_manifest=digest(receipt),sites=sites,scenarios=scenario_hashes(source["cases"]),
                pilot=list(PILOT),arms=list(PRICES),count_bound=None,search_limit=LIMIT,
                rows=nrows,logical_runs=nrows*len(PRICES))
    return source,path,prior,meta


def key(r):
    return r["case"],r["s"],r["t"]


def join_controls(candidate,reference,sites,cases):
    """Bind the candidate's pair values to a separate, validated control run."""
    reference = list(reference)
    pairs_ok(reference,sites,cases)
    earlier = {key(r):r for r in reference}
    data = list(candidate)
    pairs_ok(data,sites,cases)
    for r in data:
        validate_runs(r,earlier[key(r)],r["t"])
    return {key(r):r for r in data}


def calculate(jobs):
    source,_,prior,meta = controls(False)
    ref = [{k:r[k] for k in ("s","t","case","opt","baseline")} for r in records(prior)]
    pairs_ok(ref,source["sites"],source["cases"])
    lookup = {key(r):r for r in ref}
    data = []
    with ProcessPoolExecutor(jobs,mp_context=get_context("spawn"),initializer=setup) as pool:
        for i,(t,misses,group) in enumerate(pool.map(destination,meta["sites"]),1):
            for r in group:
                earlier = lookup[key(r)]
                r["baseline"] = earlier["baseline"]
                validate_runs(r,earlier,t)
            data.extend(group)
            print(i,t,misses,flush=True)
    pairs_ok(data,source["sites"],source["cases"])
    require(controls(False)[3]==meta,"inputs changed during run")
    write_records(PYTHON,data)
    result = digest(PYTHON)
    require(controls(False)[3]==meta,"inputs changed during save")
    PYMETA.write_text(json.dumps(dict(**meta,results=result),indent=2,sort_keys=True)+"\n")


def replay_wide(jobs,runner,raw):
    source,road,prior,meta = controls(raw)
    files = {runner:digest(runner)}
    reference = ({k:r[k] for k in ("s","t","case","opt","baseline")} for r in records(prior))
    if raw:
        inputs = reference
    else:
        files[PYTHON] = digest(PYTHON)
        files[PYMETA] = check_manifest(PYMETA,dict(**meta,results=files[PYTHON]))
        inputs = join_controls(records(PYTHON),reference,meta["sites"],source["cases"]).values()
    groups = batches(list(inputs),meta["sites"],source["cases"],False)
    out = LOCAL/("fewer-"+meta["view"])
    out.mkdir(exist_ok=True)
    work = [(road,runner,source,groups[i::jobs],raw,out,True) for i in range(jobs)]
    with ProcessPoolExecutor(jobs,mp_context=get_context("spawn")) as pool:
        counts = list(pool.map(replay,work))
    calls = sum(a for a,_,_ in counts)
    total = sum(b for _,b,_ in counts)
    target_hashes = {f:v for _,_,items in counts for f,v in items.items()}
    require(total==meta["logical_runs"] and (raw or total==calls),"missing replays")
    require(set(target_hashes)=={f"{t}.jsonl.gz" for t,_ in groups},"incomplete targets")
    files.update({out/f:v for f,v in target_hashes.items()})
    for t,group in groups:
        ref = {key(r):r for r in group}
        for r in records(out/f"{t}.jsonl.gz"):
            validate_runs(r,ref.pop(key(r)),source["sites"][t])
        require(not ref,"missing rows")
    require(controls(raw)[3]==meta,"study data changed during run")
    check_inputs(files)
    meta.update(targets=target_hashes,runner=files[runner],physical_calls=calls,
                python=files.get(PYTHON),python_manifest=files.get(PYMETA))
    print(calls,total,flush=True)
    (out/"manifest.json").write_text(json.dumps(meta,indent=2,sort_keys=True)+"\n")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--runner",type=Path,help="C++ binary supporting --fewer")
    cli.add_argument("--raw",action="store_true")
    cli.add_argument("--jobs",type=int,default=1)
    args = cli.parse_args()
    require(1<=args.jobs<=16,"job count")
    if args.runner:
        replay_wide(args.jobs,args.runner.resolve(),args.raw)
    else:
        require(not args.raw,"original needs runner")
        calculate(args.jobs)


if __name__=="__main__":
    main()
