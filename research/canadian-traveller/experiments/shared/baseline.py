"""Recover previous per-trip minima, count overlaps and reprice fixed routes."""
from collections import defaultdict
from hashlib import sha256
import gzip
import io
from itertools import groupby
import json
from math import fsum

from .model import RULES, min_cover, require


MANIFESTS={
    "budgets-original":"3d36e4f244884db13f5172acf5f42b5c270e1570440ddc6f20118eb994ce2cd3",
    "intervals":"4e468b707e7a90ec26429c5a1f1fffe5232dce4cb5d0e92e99e380427053e256",
}


def demand_order(counts,sites):
    pairs={(s,t) for s in sites for t in sites if s!=t}
    require(set(counts)==pairs,"check the demand panel")
    return sorted(pairs,key=lambda p:(-counts[p],*p))


def summary(trips,sites):
    """Equally weighted ordered pairs. Infeasible trips are recorded separately."""
    remain={(s,t) for s in sites for t in sites if s!=t}
    ratios,excess=[],[]
    for s,t,d,w,path in trips:
        require(all(type(a) is int for a in (s,t,d,w)) and d>0 and
                (s,t) in remain and type(path) is list and
                all(type(e) is int and e>=0 for e in path),"invalid journey")
        remain.remove((s,t))
        if w==-1:
            require(not path,"infeasible route has a path")
            continue
        require(path and d<=w<=2*d,"route length or cap")
        ratios.append(w/d)
        excess.append(w-d)
    require(not remain and ratios,"no feasible trips or missing pair")
    ratios.sort()
    n=len(ratios)
    return dict(feasible=n,infeasible=len(trips)-n,mean_ratio=fsum(ratios)/n,
                mean_extra_km=sum(excess)/(100000*n),p95_ratio=ratios[(19*n-1)//20],
                max_ratio=ratios[-1],shortest=excess.count(0))


class Union:
    def __init__(self,table,owner,cap):
        self.table,self.owner,self.cap=table,owner,cap
        self.total=0
        self.identical=set()
        self.marks=defaultdict(set)

    def add(self,positions,n,digest):
        """Reconstruct the exact ordered reports requested in the earlier run."""
        seen,ordered,canonical=set(),[],[]
        for e,group in groupby(positions,lambda raw:self.owner[raw][0]):
            ids=list(group)
            index=[self.owner[q][1] for q in ids]
            require(e not in seen and
                    (len(ids)==1 or index[1]-index[0] in (-1,1) and
                     index==[index[0]+i*(index[1]-index[0]) for i in range(len(ids))]),
                    "nonconsecutive chain suffix")
            seen.add(e)
            span=[self.table.cm[i] for i in ids]
            for k,size in min_cover(span,range(len(ids)),self.cap):
                ordered.append(",".join(map(str,ids[k:k+size])))
                canonical.append((e,min(index[k:k+size]),size))
        raw=" ".join(ordered).encode("ascii")
        require(len(ordered)==n and sha256(raw).hexdigest()==digest,
                "original report signature differs")
        self.total+=n
        self.identical.update(canonical)
        for e,k,size in canonical:
            self.marks[e].update(range(k,k+size))

    def finish(self):
        merged=[triplet for e,required in sorted(self.marks.items())
                for triplet in self.table.cover(e,required,self.cap)]
        dedup=sorted(self.identical)
        require(len(merged)<=len(dedup)<=self.total and
                self.table.ids(dedup,self.cap)<=self.table.ids(merged,self.cap),
                "cover mismatch")
        return self.total,dedup,merged


def archives(root,table):
    for folder,expected in MANIFESTS.items():
        data=(root/folder/"manifest.json").read_bytes()
        require(sha256(data).hexdigest()==expected,"unrecognized input records")
        hashes=json.loads(data)["targets"]
        require(set(hashes)==set(map(str,table.sites)),"wrong targets")
        for t in table.sites:
            data=(root/folder/f"{t}.jsonl.gz").read_bytes()
            require(sha256(data).hexdigest()==hashes[str(t)]["digest"],
                    "changed source archive")
            with gzip.open(io.BytesIO(data),"rb") as f:
                for line in f:
                    row=json.loads(line)
                    require(t==row["t"],"wrong destination")
                    cap=0 if folder=="budgets-original" else row["cap"]
                    yield row["s"],t,row["opt"],cap,row["plans"][0]


def recount(pool,table,root):
    owner={x:(e,j) for e,ids in enumerate(table.chains) for j,x in enumerate(ids)}
    unions={cap:Union(table,owner,cap) for cap in RULES.values()}
    prior={cap:[] for cap in unions}
    cases=defaultdict(list)
    for s,t,d,cap,row in archives(root,table):
        cases[s,t,tuple(row["path"])].append((d,cap,row))
    counts={}
    for key,(D,W,ids) in zip(cases,pool.prices(list(cases))):
        s,t,path=key
        for d,cap,row in cases[key]:
            require((D,W)==(d,row["length"]),"cost differs")
            unions[cap].add(ids,row["checks"],row["digest"])
            prior[cap].append([s,t,d,W,list(path)])
            if cap==0:
                counts[s,t]=len(ids)
    pairs=demand_order(counts,table.sites)
    answer={}
    for name,cap in RULES.items():
        total,dedup,regroup=unions[cap].finish()
        answer[name]=dict(total=total,dedup=dedup,regroup=regroup,
                          independent=summary(prior[cap],table.sites))
    return pairs,answer
