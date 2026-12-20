"""Shared queries. Chain order is the order of IDs in the exported map.

The only prices represented are cardinalities of legal reports. A certified
solution includes an actual common list and a simple route per ordered pair.
"""
from array import array
from collections import defaultdict
from dataclasses import dataclass
from hashlib import sha256
from io import BytesIO
from itertools import product
from pathlib import Path


MAP_SHA = "608c73da237f60bab08482f8e69c07e4f71d3d26f9422b0060abfc6968806c20"
RAW_SHA = "1e662844c85f1a592d7b4c20fb31bfa671217f1cc1de7399623a1f310cd34f78"
RULES = {"individual":0, "100m":10000, "250m":25000, "500m":50000, "full":None}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def min_cover(lengths, points, cap):
    """Minimum count of contiguous reports covering the marked positions.

    A nonempty cover starts no later than its first mark. Slide the first
    chosen report to the right until this mark is its start, then extend
    it through as many marks as possible. No future marks are lost.
    """
    require(cap is None or type(cap) is int and cap>=0,"invalid span")
    ordered = sorted(set(points))
    if not ordered:
        return []
    require(0<=ordered[0]<=ordered[-1]<len(lengths),"unknown position")
    if cap is None:
        return [(ordered[0],ordered[-1]-ordered[0]+1)]
    if not cap:
        return [(x,1) for x in ordered]
    out=[]
    i=0
    while i<len(ordered):
        lo=last=ordered[i]
        left=cap-lengths[lo]
        i+=1
        while i<len(ordered):
            nxt=ordered[i]
            left-=sum(lengths[last+1:nxt+1])
            if left<0:
                break
            last=nxt
            i+=1
        out.append((lo,last-lo+1))
    return out


@dataclass
class Map:
    chains: list
    arcs: list       # (chain ID, 0 for forward, 1 for reverse)
    cm: object
    sites: tuple = ()

    @classmethod
    def frozen(cls,export,raw):
        """Load only the hash-pinned Puerto Rico experiment."""
        export,raw=Path(export).read_bytes(),Path(raw).read_bytes()
        require(sha256(export).hexdigest()==MAP_SHA,"changed export")
        require(sha256(raw).hexdigest()==RAW_SHA,"changed raw map")
        with BytesIO(raw) as f:
            _,m=map(int,next(f).split())
            cm=array("q",(int(row.split()[2]) for row in f))
            require(len(cm)==m and min(cm)>0,"invalid lengths")
        chains,arcs=[],[]
        with BytesIO(export) as f:
            _,count,n,_,_=map(int,next(f).split())
            sites=tuple(int(next(f).split()[0]) for _ in range(n))
            for e,row in enumerate(f):
                fields=list(map(int,row.split()))
                _,_,w,k,forward,back=fields[:6]
                chain=tuple(fields[6:6+k])
                require(sum(cm[i] for i in chain)==w,"chain length")
                chains.append(chain)
                if forward:
                    arcs.append((e,0))
                if back:
                    arcs.append((e,1))
            require(len(chains)==count,"chain count")
        return cls(chains,arcs,cm,sites)

    def cover(self,e,marks,cap):
        lengths=[self.cm[i] for i in self.chains[e]]
        return tuple((e,k,n) for k,n in min_cover(lengths,marks,cap))

    def ids(self,reports,cap):
        """Validate every report and expand it to physical positions."""
        ids=set()
        for e,k,n in reports:
            require(all(type(x) is int for x in (e,k,n)) and
                    0<=e<len(self.chains) and 0<=k and 1<=n and
                    k+n<=len(self.chains[e]),"invalid interval")
            chunk=self.chains[e][k:k+n]
            require(n==1 or cap is None or sum(self.cm[i] for i in chunk)<=cap,
                    "multi-segment report too long")
            ids.update(chunk)
        return ids


@dataclass(frozen=True)
class State:
    rows: tuple
    reports: tuple

    @property
    def cost(self):
        return len(self.reports)


class Options:
    """Complete finite cover model of the supplied disjunctive clauses.

    For each chain it suffices to consider the greatest forward and reverse
    thresholds satisfied by an actual report list (zero when absent). Replace
    its reports by an optimal cover of the two required endpoint sets. All
    previously satisfied clauses remain satisfied, possibly at lower cost.
    """
    def __init__(self,roads,clauses,cap):
        levels=defaultdict(lambda:[{0},{0}])
        occurrences=defaultdict(list)
        self.n=len(clauses)
        for i,clause in enumerate(clauses):
            seen=set()
            require(clause,"empty clause")
            for a,k in clause:
                require(type(a) is int and type(k) is int and 0<=a<len(roads.arcs)
                        and a not in seen,"invalid directed arc")
                e,rev=roads.arcs[a]
                require(1<=k<=len(roads.chains[e]),"invalid threshold")
                seen.add(a)
                levels[e][rev].add(k)
                occurrences[e].append((i,rev,k))
        self.by_chain={}
        for e in sorted(levels):
            # Keep a cheapest state for each equal set of clauses.
            unique={}
            n=len(roads.chains[e])
            for pair in product(*map(sorted,levels[e])):
                if pair==(0,0):
                    continue
                hit=tuple(sorted({i for i,b,k in occurrences[e] if pair[b]>=k}))
                marks=set(range(n-pair[0],n)) | set(range(pair[1]))
                reports=roads.cover(e,marks,cap)
                old=unique.get(hit)
                if old is None or (len(reports),reports)<(old.cost,old.reports):
                    unique[hit]=State(hit,reports)
            self.by_chain[e]=tuple(unique[key] for key in sorted(unique))
