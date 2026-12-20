"""Check every committed move against every feasible completion on small maps."""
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

from ctp.certified import MODES, PRICES, Plan, travel
from ctp.directed_world import Trip
from ctp.graph import Graph
from ctp.mandatory import Network
from .worlds import Atlas, Trial, _cases, require

BOUNDS = {"whole":1, "optimal":1, "quarter":Fraction(5,4), "double":2}


def sweep(n,edges,flags,*,fewer=False):
    arms = PRICES if fewer else MODES
    atlas = Atlas(n,edges,flags)
    net = Network(Graph(n,edges),flags)
    counts = Counter(graphs=1,physical_worlds=atlas.full+1,journeys=0,feasible_pairs=0)

    @lru_cache(256)
    def forecast(t,blocked):
        return Plan(net,t,blocked)

    for s,t in permutations(range(n),2):
        def by_status(closed):
            return forecast(t,closed)
        for world,dist in enumerate(atlas.dist):
            opt = dist[s][t]
            if opt == inf:
                continue
            counts["feasible_pairs"] += 1
            for mode in arms:
                if mode == "local":
                    w = Trip(net,s,atlas.ids[world ^ atlas.full])
                    cost = travel(net,s,t,w.local,w.step,None,plans=by_status,mode=mode)
                    require((cost is None)==(w.pos!=t),"local endpoint")
                    if cost is None:
                        require(dist[w.pos][t]==inf,"false local stranding")
                        counts["local_stranded"] += 1
                    else:
                        require(cost==w.cost and cost>=opt,"local cost")
                    counts["journeys"] += 1
                    continue
                bound = BOUNDS.get(mode)
                trial = Trial(atlas,s,t,world,"ratio" if bound else "arrival",bound,
                              shortest=mode=="plain" if fewer else mode!="cautious")
                kwargs = (dict(mode="safe",pricing=mode,search_limit=65536)
                          if fewer else dict(mode=mode))
                cost = travel(net,s,t,trial.local,trial.step,trial.check,plans=by_status,**kwargs)
                trial.finish(cost)
                counts["journeys"] += 1
                counts["guaranteed_journeys"] += 1
                counts["multiple_closures"] += (atlas.full ^ world).bit_count()>=2
                counts["online_world_checks"] += trial.tried_worlds
                counts["moves"] += len(trial.steps)
                counts["queries"] += len(trial.queries)
                counts[mode+"_over_optimum"] += cost>opt
                counts[mode+"_zero_checks"] += not trial.queries
    forecast.cache_clear()
    require(counts["journeys"]==len(arms)*counts["feasible_pairs"],"missing journeys")
    return counts


def families():
    yield from _cases()
    yield "costly_backup", (3,[(0,1,1),(0,2,500000),(1,2,1)],[(1,0)]*3)
    yield "loop_return", (5,[(0,2,1),(0,1,12),(2,1,10),(2,3,1),(3,0,1),
                              (3,4,3),(4,0,1),(4,1,4)],[(1,0)]*7+[(1,1)])


def _verify(case):
    name,data,fewer = case
    try:
        return name,sweep(*data,fewer=fewer)
    except Exception as exc:
        raise AssertionError(case) from exc


def collect(jobs,*,fewer=False):
    work = ((name,data,fewer) for name,data in families())
    if type(jobs) is not int or jobs<1:
        raise ValueError("positive number of jobs required")
    counts = defaultdict(Counter)
    if jobs == 1:
        for name,part in map(_verify,work):
            counts[name].update(part)
    else:
        with ProcessPoolExecutor(jobs,mp_context=get_context("spawn")) as pool:
            for name,part in pool.map(_verify,work,chunksize=4):
                counts[name].update(part)
    aggregate = Counter()
    for part in counts.values():
        aggregate.update(part)
    require(aggregate["graphs"]==5124,"missing graphs")
    require(aggregate["guaranteed_journeys"]==(7 if fewer else 6)*aggregate["feasible_pairs"],
            "missing modes")
    return dict(modes=PRICES if fewer else MODES,total=aggregate,families=counts)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs",type=int,default=1)
    cli.add_argument("--output",type=Path)
    cli.add_argument("--fewer",action="store_true")
    args = cli.parse_args()
    data = json.dumps(collect(args.jobs,fewer=args.fewer),indent=2,sort_keys=True)+"\n"
    if args.output:
        args.output.write_text(data)
    print(data,end="")


if __name__=="__main__":
    main()
