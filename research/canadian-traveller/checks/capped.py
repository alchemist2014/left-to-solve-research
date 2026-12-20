"""Verify each move against all still feasible assignments on small networks.

Run nice -n 19 python3 -m checks.capped --jobs 2 for the full sweep. The
default uses a single worker. Use --output <file> to save the JSON report.
For a quick check run python3 -m unittest tests.test_capped.CompletionChecks.

Each physical link has one status for all allowed directions. Atlas builds
independent Floyd-Warshall distances. Trial tests a move before disclosing
anything at its head and also enforces the query and move bounds.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
import json
from math import inf
from multiprocessing import get_context
from pathlib import Path

from ctp.capped import travel
from ctp.certified import Plan
from ctp.graph import Graph
from ctp.mandatory import Network
from .certified import families
from .worlds import Atlas, Trial, require


# Codes 0 through 8 follow experiments/DISTANCE_CAPS.md. The final three
# stress exact optimality, the planned prefix alone and tiny search budgets.
RUNS = {
    "flexible": dict(cap=None),
    "cap125": dict(cap=Fraction(5,4)),
    "cap150": dict(cap=Fraction(3,2)),
    "cap200": dict(cap=2),
    "cap300": dict(cap=3),
    "cap350": dict(cap=Fraction(7,2)),
    "tight": dict(cap=2,soft=Fraction(23,20)),
    "loose": dict(cap=2,soft=Fraction(27,20)),
    "basic": dict(cap=2,scales=(1,)),
    "optimal": dict(cap=1),
    "cutoff0": dict(cap=2,search_limit=0),
    "cutoff2": dict(cap=2,search_limit=2),
}


def sweep(n,edges,flags):
    """Enumerate all assignments and all ordered distinct feasible terminals."""
    atlas = Atlas(n,edges,flags)
    net = Network(Graph(n,edges),flags)
    require(net.graph.scale==atlas.scale,"incorrect distance scale")
    counts = Counter(graphs=1,physical_worlds=atlas.full+1,feasible_pairs=0,journeys=0)

    @lru_cache(256)
    def forecast(t,closed):
        return Plan(net,t,closed)

    for s,t in permutations(range(n),2):
        def by_status(closed):
            return forecast(t,closed)
        for world,dist in enumerate(atlas.dist):
            opt = dist[s][t]
            if opt==inf:
                continue
            counts["feasible_pairs"] += 1
            failures = (atlas.full ^ world).bit_count()
            for name,options in RUNS.items():
                bound = options["cap"]
                trial = Trial(atlas,s,t,world,"arrival" if bound is None else "ratio",
                              bound,shortest=name in ("basic","optimal"))
                stats = {}
                cost = travel(net,s,t,trial.local,trial.step,trial.check,
                              plans=by_status,stats=stats,**options)
                trial.finish(cost)
                require(1<=len(stats["plans"])<=failures+1,"wrong number of plans")
                require(0<=stats["cutoffs"]<=stats["planned"]<=stats["searches"],
                        "inconsistent search counts")
                require(stats["searches"]<=len(trial.queries),"search without a query")
                counts["journeys"] += 1
                counts["multiple_closures"] += failures>=2
                counts["online_world_checks"] += trial.tried_worlds
                counts["moves"] += len(trial.steps)
                counts["queries"] += len(trial.queries)
                counts["searches"] += stats["searches"]
                counts["cutoffs"] += stats["cutoffs"]
                counts["planned"] += stats["planned"]
                counts[name+"_over_optimum"] += cost>opt
                counts[name+"_zero_checks"] += not trial.queries
    forecast.cache_clear()
    require(counts["journeys"]==len(RUNS)*counts["feasible_pairs"],"missing runs")
    return counts


def _verify(case):
    name,data = case
    try:
        return name,sweep(*data)
    except Exception as exc:
        raise AssertionError(case) from exc


def collect(jobs=1):
    if type(jobs) is not int or jobs<1:
        raise ValueError("positive number of jobs required")
    counts = defaultdict(Counter)
    if jobs==1:
        for name,part in map(_verify,families()):
            counts[name].update(part)
    else:
        with ProcessPoolExecutor(jobs,mp_context=get_context("spawn")) as pool:
            for name,part in pool.map(_verify,families(),chunksize=4):
                counts[name].update(part)
    total = Counter()
    for part in counts.values():
        total.update(part)
    require(total["graphs"]==5124,"missing graphs")
    require(total["physical_worlds"]==135104,"missing assignments")
    require(total["feasible_pairs"]==643687,"missing ordered terminal pairs")
    require(total["journeys"]==len(RUNS)*total["feasible_pairs"],"missing journeys")
    return dict(modes=list(RUNS),total=total,families=counts)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs",type=int,default=1)
    cli.add_argument("--output",type=Path)
    args = cli.parse_args()
    report = json.dumps(collect(args.jobs),indent=2,sort_keys=True)+"\n"
    if args.output:
        args.output.write_text(report,encoding="utf-8")
    print(report,end="")


if __name__=="__main__":
    main()
