"""Run the fixed offline protocol on every ordered pair. No network access."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from functools import lru_cache
import hashlib
import json
from multiprocessing import get_context
from pathlib import Path
from subprocess import PIPE, Popen
from time import monotonic

from ctp.bridge import navigate
from ctp.graph import shortest
from ctp.guard import guarded, restart, replan
from ctp.sim import World
from .fast.splitmix import SplitMix64
from .raw import digest
from .study import (BUDGET, REPLICATES, ROAD, LOCAL, rows, road_graph, scenarios,
                    endpoints, seed_for, write_runner_graph, reverse_dist, decode,
                    walk_cost, project)


def check(condition, detail):
    if not condition:
        raise ValueError(detail)


def input_hashes():
    """Bind every road table, including direction flags, to the frozen summary."""
    source = (ROAD/"summary.json").read_bytes()
    expected = json.loads(source)["sha256"]
    required = {"nodes.tsv","edges.tsv","hospitals.tsv","reports.tsv","alternatives.tsv"}
    check(required <= expected.keys(), "incomplete road checksums")
    for name, hashvalue in expected.items():
        check(Path(name).name==name and name.endswith(".tsv") and
              digest(ROAD/name)==hashvalue, f"input checksum {name}")
    return {**expected,"summary.json":hashlib.sha256(source).hexdigest()}


def scenario_hashes(cases):
    """SHA-256 of each sorted list of edge IDs as compact ASCII JSON."""
    return {name:hashlib.sha256(json.dumps(sorted(ids),separators=(",",":"))
                                .encode("ascii")).hexdigest()
            for name,ids in cases.items()}


def study_inputs(sites, cases, inputs):
    return dict(inputs=inputs,sites=list(sites),scenarios=scenario_hashes(cases),
                budget=BUDGET)


def check_manifest(path, expected):
    """Read and hash the same bytes. Verify fields against independent inputs."""
    contents = path.read_bytes()
    manifest = json.loads(contents)
    for key,value in expected.items():
        check(key in manifest and manifest[key]==value, f"{path.name} mismatch for {key}")
    return hashlib.sha256(contents).hexdigest()


class Engine:
    def __init__(self, runner, path):
        self.pipe = Popen([str(runner),str(path),"--trace"], stdin=PIPE, stdout=PIPE,
                          text=True, bufsize=1)
        self.calls = 0

    def query(self,s,t,seed,failed):
        self.calls += 1
        print(self.calls,s,t,BUDGET,seed,len(failed),*sorted(failed),
              file=self.pipe.stdin, flush=True)
        return decode(self.pipe.stdout.readline(),self.calls)

    def close(self):
        self.pipe.stdin.close()
        extra = self.pipe.stdout.read()
        self.pipe.stdout.close()
        result = self.pipe.wait()
        check(result == 0 and not extra, f"runner exit {result}")


def settings():
    return endpoints(rows("hospitals")), scenarios(rows("reports"),rows("alternatives"))


def load_inputs(two_way):
    g,flags = road_graph()
    sites,cases = settings()
    if two_way:
        g,flags,cases = project(g, flags, cases)
    return g,flags,sites,cases


def init_worker(executable, output, two_way):
    global G, FLAGS, SITES, CASES, RUNNER, OUT
    G,FLAGS,SITES,CASES = load_inputs(two_way)
    RUNNER,OUT = executable,output


def worlds(policy, s,t,failed, seed, labels):
    w = World(G, s, t, failed)
    options = {} if policy == navigate else {"labels": labels}
    policy(G, s, t, w.attempt, k=BUDGET, bitsource=SplitMix64(seed), notes=w.notes,
           **options)
    moves = [(e+1 if ok else -1-e) for e,ok in w.log]
    cm,n,against = walk_cost(G,FLAGS,s,t,failed,moves)
    check(cm == w.length, "walk cost")
    return (cm,n,int(against>0)),moves,any(x[0]=="switch" for x in w.notes)


def all_bridges(engine, s,t,valid, stats, crosscheck=False):
    """Replay a common random tape only when every observed outcome agrees."""
    result = {name: [] for name in valid}
    for j in range(REPLICATES):
        seed = seed_for(s,t,j)
        previous = []
        for name in valid:
            failed = CASES[name]
            hit = next((row for tested,bad,row in previous if tested & failed == bad),None)
            if hit is not None:
                stats["replayed"] += 1
                result[name].append(hit)
                continue
            length, failures, steps = engine.query(s,t,seed,failed)
            cm,n,against = walk_cost(G,FLAGS,s,t,failed,steps)
            check((cm,n)==(length,failures), "C++ walk length or observations")
            if crosscheck and j == 0 and name == "pool50":
                _, py_steps, _ = worlds(navigate,s,t,failed,seed,None)
                check(py_steps==steps,"C++ and Python disagree")
                stats["python_crosschecks"] += 1
            record = cm,n,int(against>0)
            tested = {abs(x)-1 for x in steps}
            previous.append((tested, tested & failed, record))
            result[name].append(record)
    return result


def one_target(t):
    started = monotonic()
    stats = Counter()
    engine = Engine(RUNNER, OUT / "graph.txt")
    @lru_cache(8)
    def labels(g, dest, known):
        return shortest(g, dest, known)
    try:
        sources = [s for s in SITES if s!=t]
        opt, directed = {}, {}
        for case,failed in CASES.items():
            for view,flags in ((opt,None),(directed,FLAGS)):
                distances = reverse_dist(G, flags, t, failed)
                view[case] = {s:distances[s] for s in sources}
        output = []
        for i,s in enumerate(sources):
            valid = [name for name in CASES if opt[name][s] is not None]
            bridge = all_bridges(engine,s,t,valid,stats,crosscheck=(i==0))
            memo = {}
            for name,failed in CASES.items():
                base = {"case":name,"s":s,"t":t,"blocks":len(failed),
                        "opt":opt[name][s],"clear":opt["clear"][s],
                        "directed":directed[name][s]}
                if name not in valid:
                    output.append(base)
                    continue
                check(base["directed"] is None or base["opt"]<=base["directed"],
                      "directed optimum contradicts undirected")
                runs = {"bridge": bridge[name]}
                for policy in (restart,replan,guarded):
                    key = policy.__name__
                    if key in memo:
                        result,moves,switched = memo[key]
                    else:
                        result,moves,switched = worlds(policy,s,t,failed,seed_for(s,t,0),labels)
                        # Identical actions in all other scenarios if the entire
                        # all-open path avoids their closures. Check explicitly.
                        if not result[1]:
                            memo[key] = result,moves,switched
                    if key in memo and any(x-1 in failed for x in moves):
                        result,moves,switched = worlds(policy,s,t,failed,seed_for(s,t,0),labels)
                    runs[key] = [result]
                    if policy == guarded:
                        base["switch"] = int(switched)
                        if switched:
                            stats["switch_pairs"] += 1
                            for j in range(1,REPLICATES):
                                res,_,same = worlds(policy,s,t,failed,seed_for(s,t,j),labels)
                                check(same,"fallback status changed")
                                runs[key].append(res)
                base["hit"] = int(runs["restart"][0][1]>0)
                for key,run in runs.items():
                    check(min(z[0] for z in run)>=base["opt"], "cost below optimum")
                    base[key] = " ".join(str(z[0]) for z in run)
                    base[key+"_observed"] = sum(z[1] for z in run)
                    base[key+"_reverse"] = sum(z[2] for z in run)
                output.append(base)
        check(len(output)==len(sources)*len(CASES),"missing record")
        columns = ["case","s","t","blocks","opt","clear","directed","switch","hit"]
        for key in ("bridge","restart","replan","guarded"):
            columns.extend((key,key+"_observed",key+"_reverse"))
        path = OUT / f"target-{t}.csv"
        with path.open("w",newline="") as f:
            writer = csv.DictWriter(f,fieldnames=columns)
            writer.writeheader()
            writer.writerows(output)
        stats["calls"] = engine.calls
        stats["rows"] = len(output)
        stats["labels_built"] = labels.cache_info().misses
        stats["seconds"] = round(monotonic()-started,2)
        return t,dict(stats),digest(path)
    finally:
        labels.cache_clear()
        engine.close()


def options(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("runner",type=Path)
    parser.add_argument("--jobs",type=int,default=1)
    parser.add_argument("--out",type=Path)
    parser.add_argument("--limit",type=int)
    parser.add_argument("--two-way",action="store_true")
    args = parser.parse_args(argv)
    if args.out is None:
        args.out = LOCAL / ("reversible" if args.two_way else "full")
    return args


def main():
    args = options()
    args.out.mkdir(exist_ok=True,parents=True)
    inputs = input_hashes()
    graph,_,sites,cases = load_inputs(args.two_way)
    print("Edges",len(graph.edges),"endpoints",len(sites),"scenario sizes",
          {a:len(b) for a,b in cases.items()},flush=True)
    graph_path = args.out/"graph.txt"
    write_runner_graph(graph,graph_path)
    del graph
    args.runner = args.runner.resolve()
    manifest = dict(**study_inputs(sites,cases,inputs),
                    view="reversible" if args.two_way else "full",
                    replicates=REPLICATES,runner=digest(args.runner),
                    graph=digest(graph_path),targets={})
    targets = sites[:args.limit]
    pool_args = (args.runner,args.out,args.two_way)
    all_stats = {}
    def collect(results):
        for t,stats,table_hash in results:
            check(t not in all_stats,"duplicate target")
            all_stats[t] = stats
            manifest["targets"][f"target-{t}.csv"] = table_hash
            print(len(all_stats),t,stats,flush=True)
    if args.jobs == 1:
        init_worker(*pool_args)
        collect(map(one_target,targets))
    else:
        with ProcessPoolExecutor(args.jobs,mp_context=get_context("spawn"),
                                 initializer=init_worker,initargs=pool_args) as pool:
            collect(pool.map(one_target,targets))
    check(set(all_stats)==set(targets),"incomplete experiment")
    check(digest(args.runner)==manifest["runner"] and digest(graph_path)==manifest["graph"]
          and input_hashes()==inputs,"study inputs changed during run")
    for name,expected in manifest["targets"].items():
        check(digest(args.out/name)==expected, f"target changed during run {name}")
    stats_path = args.out/"run.json"
    stats_path.write_text(json.dumps(all_stats,indent=2,sort_keys=True)+"\n")
    manifest["statistics"] = digest(stats_path)
    (args.out/"manifest.json").write_text(json.dumps(manifest,indent=2,sort_keys=True)+"\n")


if __name__ == "__main__":
    main()
