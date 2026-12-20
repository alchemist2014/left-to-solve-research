"""Independent C++ replay of distance-limited travel. See DISTANCE_CAPS.md."""
import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
import json
from multiprocessing import get_context
from pathlib import Path
import subprocess

from .advance import write_records
from .advance_replay import hazards, reusable
from .caps import (ARMS, PRIOR, PYTHON, PYMETA, candidate_hashes, check_row,
                   inputs, key, parse, parse_receipt, read_hashed, reference, validate)
from .certificate_replay import batches, check_inputs
from .certificates import audit
from .directed import pairs_ok
from .raw import digest, link_archive
from .study import LOCAL
from .summarize import require


def play(proc,job,g,a,b,code,failed,bad):
    print(job,a,b,code,len(failed),*sorted(failed),file=proc.stdin,flush=True)
    wire,stats = parse(proc.stdout.readline(),job)
    r,seen,asked = audit(g,a,b,failed,bad,wire,"safe",cap_counts=stats)
    return dict(r,**stats),seen,asked


def check_inputs_and_pairs(rows,meta,source):
    pairs_ok(rows,meta["sites"],source["cases"])
    require(len(rows)*len(ARMS)==meta["logical_runs"] and
            set(source["sites"])==set(meta["sites"]),"wrong number of outcomes")


def run(part):
    path,runner,source,groups,raw,out = part
    g = link_archive(path)
    ids = source["sites"]
    cases = {case:frozenset(edges) for case,edges in source["cases"].items()}
    bad = {case:hazards(g,closed) for case,closed in cases.items()}
    job,total,files = 0,0,{}
    with subprocess.Popen([str(runner),str(path),"--cap"],stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE,text=True,bufsize=1) as proc:
        for t,rows in groups:
            target = out/f"{t}.jsonl.gz"
            items,last = [],None
            for prev in sorted(rows,key=lambda r:(r["s"],r["case"])):
                s,case = prev["s"],prev["case"]
                if last!=s:
                    pools,last = defaultdict(list),s
                a,b,closed = ids[s],ids[t],cases[case]
                row = {k:prev[k] for k in PRIOR}
                for code,name in enumerate(ARMS):
                    total += 1
                    pool = pools[name]
                    entry = next((r for old,seen,asked,r in pool
                                  if reusable(g,seen,asked,old^closed)),None)
                    if entry is None:
                        job += 1
                        entry,seen,asked = play(proc,job,g,a,b,code,closed,bad[case])
                        if raw:
                            pool.append((closed,seen,asked,entry))
                    validate(entry,name,b,row["opt"],case)
                    if not raw:
                        require(entry==prev[name],f"parity failure {s} {t} {case} {name}")
                    row[name] = entry
                items.append(row)
            write_records(target,items)
            files[target.name] = digest(target)
            print("original" if raw else "compressed",t,job,total,flush=True)
        proc.stdin.close()
        require(not proc.stdout.read() and proc.wait()==0,"runner error")
    return job,total,files


def replay(jobs,runner,raw):
    source,road,prior,meta = inputs(raw)
    ref = reference(source,prior,meta)
    files = {runner:digest(runner)}
    if raw:
        rows = list(ref.values())
    else:
        files[PYTHON],files[PYMETA] = candidate_hashes(meta)
        rows = list(read_hashed(PYTHON,files[PYTHON]))
        for r in rows:
            check_row(r,ref[key(r)],r["t"])
    check_inputs_and_pairs(rows,meta,source)
    groups = batches(rows,meta["sites"],source["cases"],False)
    out = LOCAL/("caps-"+meta["view"])
    out.mkdir(exist_ok=True)
    work = [(road,runner,source,groups[i::jobs],raw,out) for i in range(jobs)]
    with ProcessPoolExecutor(jobs,mp_context=get_context("spawn")) as pool:
        counts = list(pool.map(run,work))
    calls,total = sum(a for a,_,_ in counts),sum(b for _,b,_ in counts)
    targets = {k:h for _,_,d in counts for k,h in d.items()}
    require(total==meta["logical_runs"] and (raw or calls==total),"missing outcomes")
    require(set(targets)=={f"{t}.jsonl.gz" for t,_ in groups},"wrong targets")
    for t,_ in groups:
        name = f"{t}.jsonl.gz"
        files[out/name] = targets[name]
        for r in read_hashed(out/name,targets[name]):
            require(r["t"]==t,"wrong target")
            check_row(r,ref.pop(key(r)),source["sites"][t])
    require(not ref and inputs(raw)[3]==meta,"incomplete results or input change")
    check_inputs(files)
    receipt = dict(**meta,targets=targets,physical_calls=calls,runner=files[runner],
                   python=files.get(PYTHON),python_manifest=files.get(PYMETA))
    parse_receipt(receipt,total)
    print(calls,total,flush=True)
    (out/"manifest.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("runner",type=Path)
    cli.add_argument("--raw",action="store_true")
    cli.add_argument("--jobs",type=int,default=1)
    args = cli.parse_args()
    require(1<=args.jobs<=16,"job count")
    replay(args.jobs,args.runner.resolve(),args.raw)
