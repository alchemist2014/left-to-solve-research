"""Independent check of every original-map optimum and every stranded endpoint."""
import argparse
from collections import Counter,defaultdict
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context
import json
from pathlib import Path

import numpy as np
import scipy
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import dijkstra

from experiments.advance import ARMS, LENGTH, pairs_ok
from ctp.certified import MODES
from experiments.advance_replay import records, raw_mapping
from experiments.raw import digest
from experiments.run_study import check_manifest, scenario_hashes
from experiments.study import LOCAL, BUDGET
from experiments.summarize import require


class Dataset:
    def __init__(self,path):
        with path.open() as f:
            self.n, m = map(int, f.readline().split())
            data = np.loadtxt(f,dtype=np.int64,ndmin=2)
        require(data.shape==(m,5),"raw shape")
        a,b,w,fwd,rev = data.T
        require(w.sum(dtype=object)<2**52,"distance precision")
        i, j = np.flatnonzero(fwd),np.flatnonzero(rev)
        # Reverse each directed arc. Retain physical identity until closures
        # have been removed, then keep the minimum among surviving parallels.
        u = np.concatenate((b[i],a[j]))
        v = np.concatenate((a[i],b[j]))
        e = np.concatenate((i,j))
        order = np.lexsort((e,w[e],v,u))
        self.key = (u*self.n+v)[order]
        self.index = e[order]
        self.w = w[self.index]
        self.g = None
        self.last = None

    def labels(self,t,closed):
        closed = frozenset(closed)
        if self.last != closed:
            live = ~np.isin(self.index,list(closed))
            key = self.key[live]
            use = np.flatnonzero(live)[np.r_[True,key[1:]!=key[:-1]]] if len(key) else []
            u,v = divmod(self.key[use], self.n)
            self.g = csr_matrix((self.w[use].astype(float),(u,v)),shape=(self.n,self.n))
            self.last = closed
        return dijkstra(self.g,directed=True,indices=t)


def init():
    global G
    G = Dataset(LOCAL/"raw.txt")


def verify(block):
    name,failed,targets = block
    stats = Counter()
    for t,group in targets.items():
        require(type(t) is int and 0<=t<G.n,"invalid target")
        d = G.labels(t,failed)
        for s,opt,stops in group:
            require(type(s) is int and 0<=s<G.n,"invalid source")
            require(d[s]==opt,f"oracle discrepancy at {name}-{s}-{t}")
            stats["optima"] += 1
            for v in stops:
                require(type(v) is int and 0<=v<G.n,"invalid stranded vertex")
                require(np.isinf(d[v]),f"incorrect stranded endpoint {name}-{v}-{t}")
                stats["stranded"] += 1
    return name,dict(stats)


def replay_inputs(directory, length, certified=False):
    """Verify the archive, mapping and compressed reference against one replay."""
    name = "original-length" if length else "original"
    prefix = "length" if length else "advance"
    require(not (length and certified),"select one experiment")
    if certified:
        name,prefix = "certified-original","original"
    source,mapping = raw_mapping(directory)
    src = directory/(name+".jsonl.gz")
    ref = (directory/"original"/"manifest.json" if certified
           else directory/(prefix+"-manifest.json"))
    hashes = dict(graph=digest(directory/"raw.txt"),mapping=mapping,results=digest(src),
                  reference=digest(directory/(prefix+".jsonl.gz")),
                  reference_manifest=digest(ref))
    require(hashes["graph"]==source["road"],"map hash")
    arms = MODES if certified else LENGTH if length else ARMS
    expected = dict(**hashes,view="original",arms=list(arms),
                    sites=sorted(source["sites"]),
                    scenarios=scenario_hashes(source["cases"]))
    if certified:
        expected.update(count_bound=None,search_limit=128)
    else:
        expected.update(budget=BUDGET)
    hashes["replay_manifest"] = check_manifest(directory/name/"manifest.json",expected)
    return source,src,hashes


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs",type=int,default=3)
    cli.add_argument("--output",type=Path)
    cli.add_argument("--length",action="store_true")
    cli.add_argument("--certified",action="store_true")
    args = cli.parse_args()
    manifest,src,hashes = replay_inputs(LOCAL,args.length,args.certified)
    sites = manifest["sites"]
    groups = defaultdict(lambda:defaultdict(list))
    arms = MODES if args.certified else LENGTH if args.length else ARMS
    data = list(records(src))
    pairs_ok(data,sites,manifest["cases"])
    for r in data:
        t = sites[r["t"]]
        for k in arms:
            end = r[k]["end"]
            require(type(end) is int and 0<=end<manifest["vertices"]
                    and (end==t)==(r[k]["cost"] is not None),"bad endpoint")
        stops = [r[k]["end"] for k in arms if r[k]["cost"] is None]
        groups[r["case"]][t].append((sites[r["s"]],r["opt"],stops))
    tasks = [(name,manifest["cases"][name],dict(batch)) for name,batch in groups.items()]
    out = {"numpy":np.__version__,"scipy":scipy.__version__,**hashes,
           "scenarios":scenario_hashes(manifest["cases"]),"cases":{}}
    out["archive"] = out.pop("results")
    with ProcessPoolExecutor(args.jobs,mp_context=get_context("spawn"),initializer=init) as pool:
        for name,stat in pool.map(verify,tasks):
            print(name,stat,flush=True)
            out["cases"][name] = stat
    require(replay_inputs(LOCAL,args.length,args.certified)[2]==hashes,"oracle inputs changed")
    if args.output:
        args.output.write_text(json.dumps(out,indent=2,sort_keys=True)+"\n")


if __name__=="__main__":
    main()
