"""Audit each compressed C++ trace against Python or run original segments."""
import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
import json
from multiprocessing import get_context
from pathlib import Path
import subprocess

from ctp.certified import MODES, PRICES
from .advance import ARMS, write_records
from .advance_replay import (compressed, hazards, parse, raw_mapping, records,
                             reusable)
from .certificates import audit, check_bound, prior_inputs, save, shared
from .directed import pairs_ok
from .raw import digest, link_archive
from .run_study import check_manifest, input_hashes, study_inputs
from .study import LOCAL, ROOT
from .summarize import require


def validate_sources(source,sites,cases):
    require(sorted(source["sites"])==sites and
            {k:len(v) for k,v in source["cases"].items()}=={k:len(v) for k,v in cases.items()},
            "wrong sites or scenario sizes")


def check_inputs(digests):
    for path,h in digests.items():
        require(digest(path)==h, f"{path.name} changed")


def batches(data,sites,cases,raw):
    targets = defaultdict(list)
    pairs_ok(data,sites,cases)
    for r in data:
        if raw:
            r = dict(case=r["case"],s=r["s"],t=r["t"],opt=r["opt"],
                     baseline=r["shortest-local"]["cost"])
        targets[r["t"]].append(r)
    return sorted(targets.items())


def inputs(raw,runner):
    sites,cases,_,prior = prior_inputs()
    road = LOCAL/("raw.txt" if raw else "mixed.txt")
    mapping = None
    if raw:
        source,mapping = raw_mapping(LOCAL)
        ref,meta = LOCAL/"original.jsonl.gz",LOCAL/"original"/"manifest.json"
        expected = dict(**study_inputs(sites,source["cases"],prior["inputs"]),view="original",
                        graph=source["road"],mapping=mapping,arms=list(ARMS),
                        reference=prior["baseline_archive"],reference_manifest=prior["baseline_manifest"])
    else:
        source = compressed(road)
        ref,meta = LOCAL/"certified.jsonl.gz",LOCAL/"certified-manifest.json"
        expected = prior.copy()
    validate_sources(source,sites,cases)
    expected["results"] = digest(ref)
    ref_hash = check_manifest(meta,expected)
    require(digest(road)==source["road"],"graph digest mismatch")
    hashes = {road:source["road"],runner:digest(runner),ref:expected["results"],
              meta:ref_hash,ROOT/"GUARANTEES.md":prior["protocol"]}
    if raw:
        hashes[LOCAL/"raw.json"] = mapping
    manifest = dict(**shared(sites,source["cases"],prior["inputs"]),
                    view="original" if raw else "compressed",graph=hashes[road],
                    mapping=mapping,runner=hashes[runner],reference=hashes[ref],
                    reference_manifest=hashes[meta])
    groups = batches(list(records(ref)),sites,cases,raw)
    return road,source,groups,hashes,manifest


def replay(part):
    road,runner,source,groups,raw,out,fewer = part
    arms = PRICES if fewer else MODES
    command = [str(runner),str(road)]
    if fewer:
        command.append("--fewer")
    g = link_archive(road)
    ids = source["sites"]
    cases = {name:frozenset(c) for name,c in source["cases"].items()}
    bad = {name:hazards(g,c) for name,c in cases.items()}
    job,total,files = 0,0,{}
    with subprocess.Popen(command,stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE,text=True,bufsize=1) as proc:
        for t,rows in groups:
            target = out/f"{t}.jsonl.gz"
            processed = []
            old = None
            for prev in sorted(rows,key=lambda r:(r["s"],r["case"])):
                s,case = prev["s"],prev["case"]
                if old != s:
                    old,pools = s,defaultdict(list)
                a,b,failed = ids[s],ids[t],cases[case]
                r = dict(s=s,t=t,case=case,opt=prev["opt"],baseline=prev["baseline"])
                for code,name in enumerate(arms):
                    mode = "safe" if fewer else name
                    total += 1
                    pool = pools[name]
                    cached = next((item for prior,seen,q,item in pool
                                   if reusable(g,seen,q,prior^failed)),None)
                    if cached is None:
                        job += 1
                        print(job,a,b,code,len(failed),*sorted(failed),file=proc.stdin,flush=True)
                        wire = parse(proc.stdout.readline(),job)
                        entry,visited,probes = audit(g,a,b,failed,bad[case],wire,mode)
                        if raw:
                            pool.append((failed,visited,probes,entry))
                    else:
                        entry = cached
                    check_bound(mode,r["opt"],entry["cost"])
                    if not raw and entry!=prev[name]:
                        raise ValueError(f"parity failed at {(s,t,case,name)} {entry} {prev[name]}")
                    r[name] = entry
                processed.append(r)
            write_records(target,processed)
            files[target.name] = digest(target)
            print("original" if raw else "compressed",t,job,total,flush=True)
        proc.stdin.close()
        require(not proc.stdout.read() and proc.wait()==0,"runner failure")
    return job,total,files


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("runner",type=Path)
    cli.add_argument("--raw",action="store_true")
    cli.add_argument("--jobs",type=int,default=1)
    args = cli.parse_args()
    raw,jobs,runner = args.raw,args.jobs,args.runner.resolve()
    require(1<=jobs<=16,"jobs out of range")
    road,source,groups,hashes,manifest = inputs(raw,runner)
    out = LOCAL/("certified-original" if raw else "certified-mirror")
    out.mkdir(exist_ok=True)
    work = [(road,runner,source,groups[i::jobs],raw,out,False) for i in range(jobs)]
    with ProcessPoolExecutor(jobs,mp_context=get_context("spawn")) as pool:
        counts = list(pool.map(replay,work))
    calls,total = sum(a for a,_,_ in counts),sum(b for _,b,_ in counts)
    files = {k:v for _,_,objects in counts for k,v in objects.items()}
    nrows = sum(len(group) for t,group in groups)
    require(total==nrows*len(MODES) and (raw or calls==total),"incomplete execution")
    require(set(files)=={f"{t}.jsonl.gz" for t,_ in groups},"incomplete archive")
    manifest.update(rows=nrows,physical_calls=calls,logical_runs=total,targets=files)
    hashes.update({out/k:v for k,v in files.items()})
    check_inputs(hashes)
    if raw:
        data = [r for t,_ in groups for r in records(out/f"{t}.jsonl.gz")]
        manifest.update(save(out.name,data,source["sites"],source["cases"]))
    check_inputs(hashes)
    require(input_hashes()==manifest["inputs"],"tables changed")
    print(calls,total,flush=True)
    (out/"manifest.json").write_text(json.dumps(manifest,indent=2,sort_keys=True)+"\n")


if __name__=="__main__":
    main()
