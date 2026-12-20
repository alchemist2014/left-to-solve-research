"""Separate directed diagnostic. Local replanning can get stranded."""
import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
import csv
from functools import lru_cache
from heapq import heappop, heappush
import json
from multiprocessing import get_context
from statistics import fmean

from .raw import digest
from .run_study import check_manifest, input_hashes, settings, study_inputs
from .study import LOCAL, ROOT, REPLICATES, road_graph
from .summarize import nearest, require


def reverse_tree(g, flags, t, known):
    dist, pred = [None]*g.n, [None]*g.n
    dist[t] = 0
    q = [(0,t)]
    while q:
        d,y = heappop(q)
        if d != dist[y]:
            continue
        for x,w,e in g.adj[y]:
            if e in known:
                continue
            u,v,_ = g.edges[e]
            fwd,rev = flags[e]
            if not ((x==u and fwd) or (x==v and rev)):
                continue
            if dist[x] is None or dist[x]>d+w:
                dist[x] = d+w
                pred[x] = e
                heappush(q,(d+w,x))
    return dist,pred


def route(g,pred,x,t):
    while x != t:
        if pred[x] is None:
            raise ValueError("no remaining route")
        yield pred[x]
        x = g.other(pred[x],x)


def attempt(g,flags,s,t,failed,observe,labels=None):
    """Return a missing cost on stranding. Query only incident edge statuses."""
    known,steps,cost,pos = set(),[],0,s
    while pos != t:
        if observe:
            known.update(e for _,_,e in g.adj[pos] if e in failed)
        d,pred = (reverse_tree(g,flags,t,known) if labels is None else labels(frozenset(known)))
        if d[pos] is None:
            return None,steps,known
        for e in route(g,pred,pos,t):
            if e in failed:
                known.add(e)
                break
            steps.append(e)
            pos = g.other(e,pos)
            cost += g.edges[e][2]
            if observe and pos != t:
                new = {edge for _,_,edge in g.adj[pos] if edge in failed} - known
                if new:
                    known.update(new)
                    break
    return cost,steps,known


def validate(g,flags,s,t,closed,steps,complete,distances=None):
    """Check road directions, traversal, and true reachability when stranded."""
    pos,length = s,0
    for e in steps:
        u,v,w = g.edges[e]
        a,b = flags[e]
        require(e not in closed and pos != t,"unavailable step")
        if pos==u and a:
            pos = v
        elif pos==v and b:
            pos = u
        else:
            raise ValueError("direction or continuity violation")
        length += w
    require(complete == (pos==t),"termination mismatch")
    if not complete:
        if distances is None:
            distances = reverse_tree(g,flags,t,closed)[0]
        require(distances[pos] is None,"falsely reported stranded")
    return length


def full_reference(directory, sites, cases, inputs):
    """Require a complete full-view run on these tables and closure sets."""
    expected = dict(**study_inputs(sites,cases,inputs),view="full",replicates=REPLICATES,
                    graph=digest(directory/"graph.txt"),statistics=digest(directory/"run.json"))
    path = directory/"manifest.json"
    reference = check_manifest(path,expected)
    targets = {f"target-{t}.csv":digest(directory/f"target-{t}.csv") for t in sites}
    require(check_manifest(path,{"targets":targets})==reference,"full manifest changed")
    return dict(reference=reference,targets=targets,graph=expected["graph"])


def pairs_ok(records, sites, cases):
    expected = {(case,s,t) for case in cases for s in sites for t in sites if s!=t}
    for r in records:
        key = r["case"],r["s"],r["t"]
        require(type(r["s"]) is int and type(r["t"]) is int and key in expected,
                "unexpected or repeated pair")
        expected.remove(key)
    require(not expected,"incomplete pairs")


def target_records(reader, t, sites, cases, ideals):
    """Check the CSV against independently recomputed directed distances."""
    remaining = {(case,s) for case in cases for s in sites if s!=t}
    for row in reader:
        name,s = row["case"],int(row["s"])
        require(int(row["t"])==t and (name,s) in remaining,
                "wrong target or unexpected or repeated pair")
        remaining.remove((name,s))
        require(int(row["blocks"])==len(cases[name]),"incorrect closure count")
        ideal = int(row["directed"]) if row["directed"] else None
        require(ideal==ideals[name][s],"directed optimum changed")
        yield name,s,ideal
    require(not remaining,"incomplete target")


def init():
    global G,FLAGS,SITES,CASES
    G,FLAGS = road_graph()
    SITES,CASES = settings()


def destination(t):
    @lru_cache(16)
    def labels(known):
        return reverse_tree(G,FLAGS,t,known)
    output = []
    ideals = {name:reverse_tree(G,FLAGS,t,closed)[0] for name,closed in CASES.items()}
    with (LOCAL/"full"/f"target-{t}.csv").open() as f:
        for name,s,ideal in target_records(csv.DictReader(f),t,SITES,CASES,ideals):
            closed = CASES[name]
            data = dict(case=name,s=s,t=t,opt=ideal)
            if ideal is not None:
                for key,observe in (("attempted",False),("incident",True)):
                    cost,steps,known = attempt(G,FLAGS,s,t,closed,observe,labels)
                    length = validate(G,FLAGS,s,t,closed,steps,cost is not None,ideals[name])
                    require(known<=closed and (cost is None or ideal<=cost==length),
                            "false observation or invalid cost")
                    data[key] = cost
                    data[key+"_found"] = len(known)
            output.append(data)
    labels.cache_clear()
    return output


def stats(group, key):
    eligible = [r for r in group if r["opt"] is not None]
    finished = [r for r in eligible if r[key] is not None]
    ratios = [r[key]/r["opt"] for r in finished]
    seen = [r for r in finished if r[key+"_found"]]
    return dict(pairs=len(group), disconnected=len(group)-len(eligible),
                finished=len(finished),stranded=len(eligible)-len(finished),
                observed=sum(r[key+"_found"]>0 for r in eligible),
                observed_finished=len(seen), exact=sum(x==1 for x in ratios),
                mean=fmean(ratios) if ratios else None,
                observed_mean=fmean(r[key]/r["opt"] for r in seen) if seen else None,
                mean_excess_km=fmean(r[key]-r["opt"] for r in finished)/100000 if ratios else None,
                p95=nearest(ratios,95) if ratios else None,
                max=max(ratios,default=None))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs",type=int,default=1)
    args = parser.parse_args()
    inputs = input_hashes()
    targets,cases = settings()
    reference = full_reference(LOCAL/"full",targets,cases,inputs)
    all_cases = defaultdict(list)
    with ProcessPoolExecutor(args.jobs,mp_context=get_context("spawn"),initializer=init) as pool:
        for batch in pool.map(destination,targets):
            for row in batch:
                all_cases[row["case"]].append(row)
    result = {}
    pairs_ok((r for group in all_cases.values() for r in group),targets,cases)
    for name,sample in all_cases.items():
        result[name] = {key:stats(sample,key) for key in ("attempted","incident")}
        print(name,result[name]["attempted"],flush=True)
    require(input_hashes()==inputs and full_reference(LOCAL/"full",targets,cases,inputs)
            ==reference,"directed inputs changed during run")
    table = LOCAL/"directed.csv"
    with table.open("w",newline="") as f:
        writer = csv.DictWriter(f,fieldnames=["case","s","t","opt","attempted",
                                              "attempted_found","incident","incident_found"])
        writer.writeheader()
        for group in all_cases.values():
            writer.writerows(group)
    summary = ROOT/"results"/"directed.json"
    summary.write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
    manifest = dict(**study_inputs(targets,cases,inputs),**reference,view="full",
                    rows=sum(map(len,all_cases.values())),results=digest(table),
                    summary=digest(summary))
    (LOCAL/"directed-manifest.json").write_text(json.dumps(manifest,sort_keys=True,indent=2)+"\n")


if __name__ == "__main__":
    main()
