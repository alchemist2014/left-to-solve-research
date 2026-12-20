"""Recompute all compressed traces in C++, then audit the raw OSM control."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from collections import defaultdict
import gzip
from hashlib import sha256
import json
from multiprocessing import get_context
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from .advance import ARMS, LENGTH, digest as trace_digest, save, pairs_ok, write_records
from .raw import digest, link_archive
from .run_study import check_manifest, input_hashes, settings, study_inputs
from .study import LOCAL, BUDGET, rows, scenarios, endpoints
from .summarize import require


def parse(line, job):
    a = list(map(int,line.split()))
    require(len(a)>=4 and a[0]==job and a[1]>=-1 and 0<=a[2]<=len(a)-4,"bad trace")
    k = a[2]+3
    require(a[k]>=0 and len(a)==k+1+2*a[k],"missing check data")
    return (None if a[1]==-1 else a[1], a[3:k], list(zip(a[k+1::2],a[k+2::2])))


def hazards(g, failed):
    d = defaultdict(set)
    for e in failed:
        d[g.u[e]].add(e)
        d[g.v[e]].add(e)
    return dict(d)


def audit(g, s, t, closed, bad, wire, advance, history=None):
    cost, steps, checks = wire
    require(advance or not checks,"unauthorized queries")
    cur, length, seen, found = s,0,set(),set()
    index, queries = 0,set()
    for i in range(len(steps)+1):
        seen.add(cur)
        if cur==t:
            require(i==len(steps),"traversed beyond destination")
            break
        if cur in bad:
            found.update(bad[cur])
        # The stream encodes the location but not the time of a remote query.
        # Match its earliest feasible visit in order. The paired Python tests
        # additionally compare every position and physical link ID.
        while index<len(checks) and checks[index][0]==cur:
            _,e = checks[index]
            require(0<=e<len(g.u) and e not in queries,"invalid repeated query")
            require(g.u[e] not in seen and g.v[e] not in seen,"prior disclosure")
            queries.add(e)
            if e in closed:
                found.add(e)
            index += 1
        if i==len(steps):
            break
        e = steps[i]
        require(e not in closed,"illegal travel on a closure")
        cur, w = g.step(cur,e)
        length += w
    require(index==len(checks),"missing query position")
    require((cost is None and cur!=t) or (cur==t and cost==length),"wrong endpoint or cost")
    if history is not None:
        history.append((seen,queries))
    return dict(cost=cost,walked=length,end=cur,queries=len(checks),
                stops=len({x for x,_ in checks}),hits=len(queries & closed),
                found=len(found),moves=len(steps),digest=trace_digest(steps,checks))


def reusable(g, steps_seen, queries, difference):
    return all(e not in queries and g.u[e] not in steps_seen and g.v[e] not in steps_seen
               for e in difference)


def compressed(path):
    sites = endpoints(rows("hospitals"))
    flags = rows("edges")
    # The two compressed sweeps share a graph. Never expose a truncated file.
    with TemporaryDirectory(dir=path.parent) as directory:
        temp = Path(directory)/path.name
        with temp.open("w",encoding="ascii",newline="\n") as out:
            print(sum(1 for _ in rows("nodes")),sum(1 for _ in rows("edges")),file=out)
            for row in flags:
                print(*(row[k] for k in ("u","v","cm","forward","reverse")),file=out)
        graph_hash = digest(temp)
        if not path.exists() or digest(path)!=graph_hash:
            temp.replace(path)
    groups = scenarios(rows("reports"),rows("alternatives"))
    return dict(road=graph_hash,sites={s:s for s in sites},cases=groups)


def raw_mapping(directory):
    """Read exactly the bytes being fingerprinted, including every closure ID."""
    contents = (directory/"raw.json").read_bytes()
    source = json.loads(contents)
    with (directory/"raw.txt").open() as stream:
        n,m = map(int,stream.readline().split())
    require((source["vertices"],source["edges"])==(n,m),"wrong raw dimensions")
    sites = {int(s):v for s,v in source["sites"].items()}
    require(len(sites)==len(source["sites"]) and
            all(type(v) is int and 0<=v<n for v in sites.values()) and
            len(set(sites.values()))==len(sites),"invalid site mapping")
    for ids in source["cases"].values():
        require(all(type(e) is int and 0<=e<m for e in ids) and
                len(ids)==len(set(ids)) and len(ids)<=BUDGET,"invalid closure mapping")
    source["sites"] = sites
    return source,sha256(contents).hexdigest()


def replay(part):
    path, executable, source, subset, raw, out, arms = part
    g = link_archive(path)
    sites = source["sites"]
    closed = {case:frozenset(group) for case,group in source["cases"].items()}
    bad = {case:hazards(g,group) for case,group in closed.items()}
    job, total = 0,0
    files = {}
    with subprocess.Popen([str(executable),str(path)],stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE,text=True,bufsize=1) as runner:
        for t, data in subset:
            processed, cache = [], defaultdict(list)
            for prev in sorted(data,key=lambda p:(p["s"],p["case"])):
                case,s = prev["case"],prev["s"]
                a,b,failed = sites[s],sites[t],closed[case]
                row = dict(case=case,s=s,t=t,opt=prev["opt"])
                # This archive has no initial disconnection. The raw optimum
                # and the last vertex of each failed trip are checked offline.
                require(row["opt"] is not None,"directed pair disconnected")
                for name,(penalty,advance) in arms.items():
                    total += 1
                    pool = cache[s,name]
                    cached = next((result for earlier,seen,q,result in pool
                                   if reusable(g,seen,q,earlier ^ failed)),None)
                    if cached is None:
                        job += 1
                        mode = {None:-1,(1,4):-2,(1,1):-3,(4,1):-4}.get(penalty,penalty)
                        print(job,a,b,BUDGET,mode,int(advance),len(failed),*sorted(failed),
                              file=runner.stdin,flush=True)
                        wire = parse(runner.stdout.readline(),job)
                        history = []
                        result = audit(g,a,b,failed,bad[case],wire,advance,history)
                        if raw:
                            seen,queries = history[0]
                            pool.append((failed,seen,queries,result))
                    else:
                        result = cached
                    if not raw and result!=prev[name]:
                        raise ValueError(f"parity failure {s} {t} {case} {name} {prev[name]} {result}")
                    row[name] = result
                processed.append(row)
                if len(pool)>len(closed):
                    raise AssertionError("cache grew unexpectedly")
                if raw and len(processed)%len(closed)==0:
                    cache.clear()
            target = out/f"{t}.jsonl.gz"
            write_records(target,processed)
            files[target.name] = digest(target)
            print("raw" if raw else "compressed",t,job,total,flush=True)
        runner.stdin.close()
        require(not runner.stdout.read() and runner.wait()==0,"runner failure")
    return job,total,files


def records(path):
    with gzip.open(path,"rt",encoding="utf-8") as f:
        for line in f:
            yield json.loads(line)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("runner",type=Path)
    parser.add_argument("--raw",action="store_true")
    parser.add_argument("--jobs",type=int,default=1)
    parser.add_argument("--length",action="store_true")
    args=parser.parse_args()
    require(1<=args.jobs<=16,"jobs out of range")
    raw = args.raw
    arms = LENGTH if args.length else ARMS
    inputs = input_hashes()
    sites,cases = settings()
    prefix = "length" if args.length else "advance"
    src = LOCAL/(prefix+".jsonl.gz")
    reference = digest(src)
    ref_path = LOCAL/(prefix+"-manifest.json")
    ref_hash = check_manifest(ref_path, dict(**study_inputs(sites,cases,inputs),
                                             view="compressed",arms=list(arms),results=reference))
    path = LOCAL/("raw.txt" if raw else "mixed.txt")
    if raw:
        source,mapping = raw_mapping(LOCAL)
    else:
        source = compressed(path)
    require(sorted(source["sites"])==sites and
            {k:len(v) for k,v in source["cases"].items()}=={k:len(v) for k,v in cases.items()},
            "site or scenario mismatch")
    require(digest(path)==source["road"],"graph changed")
    runner = args.runner.resolve()
    h = digest(runner)
    out = LOCAL/(("original" if raw else "mirror")+("-length" if args.length else ""))
    out.mkdir(exist_ok=True)
    prior = list(records(src))
    pairs_ok(prior,source["sites"],source["cases"])
    targets = defaultdict(list)
    for r in prior:
        targets[r["t"]].append(r)
    ordered = sorted(targets.items())
    work = [(path,runner,source,ordered[i::args.jobs],raw,out,arms) for i in range(args.jobs)]
    with ProcessPoolExecutor(args.jobs,mp_context=get_context("spawn")) as pool:
        counts = list(pool.map(replay,work))
    calls = sum(j for j,_,_ in counts)
    total = sum(n for _,n,_ in counts)
    files = {k:v for _,_,batch in counts for k,v in batch.items()}
    require(total==len(arms)*len(prior) and (raw or calls==total),"missing runs")
    require(set(files)=={f"{t}.jsonl.gz" for t in sites},"incomplete target archives")
    manifest = dict(**study_inputs(sites,source["cases"],inputs),
                    graph=source["road"],runner=h,reference=reference,
                    reference_manifest=ref_hash,view="original" if raw else "compressed",
                    arms=list(arms),targets=files,gzip_mtime=0,
                    rows=len(prior), physical_calls=calls, logical_runs=total)
    snapshot = [r for t,_ in ordered for r in records(out/f"{t}.jsonl.gz")]
    pairs_ok(snapshot,source["sites"],source["cases"])

    def verify_files():
        require(not raw or digest(LOCAL/"raw.json")==mapping,"mapping changed during replay")
        require(digest(runner)==h and digest(path)==source["road"] and input_hashes()==inputs
                and digest(src)==reference and digest(ref_path)==ref_hash,"inputs changed during replay")
        require(all(digest(out/name)==value for name,value in files.items()),"target archive changed")

    verify_files()
    if raw:
        manifest["mapping"] = mapping
        manifest.update(save(snapshot,out.name,source["sites"],source["cases"],arms))
        verify_files()
    print({k:v for k,v in manifest.items() if k not in ("targets","inputs","scenarios","sites")})
    (out/"manifest.json").write_text(json.dumps(manifest,indent=2,sort_keys=True)+"\n")


if __name__=="__main__":
    main()
