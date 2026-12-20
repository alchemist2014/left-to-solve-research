"""Freeze every original direction-tagged road segment before loading reports."""
import argparse
from array import array
from hashlib import sha256
import json
from pathlib import Path

from .study import LOCAL, ROAD, rows, endpoints, scenarios
from .summarize import require


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def freeze(r, path):
    """Use PBF node and way encounter order, independent of matched locations."""
    with path.open("w", encoding="ascii", newline="\n") as f:
        print(len(r.osm),len(r.u),file=f)
        for data in zip(r.u,r.v,r.cm,r.forward,r.reverse,strict=True):
            print(*map(int,data),file=f)
    return digest(path)


def project_raw(r, nodes, sites, alternatives):
    sites = set(sites)
    required = {int(row["osm"]):int(row["id"]) for row in nodes if int(row["id"]) in sites}
    loc = {required[u]:i for i,u in enumerate(r.osm) if u in required}
    require(loc.keys()==sites,"missing site")
    keys = {}
    for row in alternatives:
        idx = int(row["edge"])
        pair = int(row["way"]),int(row["part"])
        require(keys.setdefault(pair,idx)==idx, "ambiguous physical-ID mapping")
    links = {}
    for e,(way,part) in enumerate(zip(r.way,r.part,strict=True)):
        idx = keys.get((int(way),int(part)))
        if idx is not None:
            require(idx not in links,"one compressed segment has multiple raw matches")
            links[idx] = e
    require(len(links)==len(keys),"unmatched report segment")
    return loc,links


class Links:
    """Compact independent step checker using the frozen runner input."""
    def __init__(self,n):
        self.n = n
        self.u,self.v,self.cm = array("I"),array("I"),array("Q")
        self.fwd,self.rev = array("B"),array("B")

    def step(self,u,e):
        if e<0 or e>=len(self.u):
            raise ValueError("unknown segment")
        if self.u[e]==u and self.fwd[e]:
            return self.v[e],self.cm[e]
        if self.v[e]==u and self.rev[e]:
            return self.u[e],self.cm[e]
        raise ValueError("jump or forbidden direction")


def link_archive(path):
    with path.open() as f:
        n,m = map(int,f.readline().split())
        links = Links(n)
        for line in f:
            u,v,w,a,b = map(int,line.split())
            require(0<=u<n and 0<=v<n and w>0 and a in (0,1) and b in (0,1),"invalid segment")
            links.u.append(u)
            links.v.append(v)
            links.cm.append(w)
            links.fwd.append(a)
            links.rev.append(b)
    require(len(links.u)==m, "incomplete raw links")
    return links


def main():
    from .roads.prepare import PBF_SHA256, read_roads
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pbf",type=Path)
    args = parser.parse_args()
    require(digest(args.pbf)==PBF_SHA256,"unexpected road source")
    LOCAL.mkdir(exist_ok=True,parents=True)
    r = read_roads(args.pbf)
    target = LOCAL/"raw.txt"
    h = freeze(r,target)
    print("OSM only",len(r.osm),len(r.u),h,flush=True)

    # Only now access the report-related tables. ID provenance was separately
    # checked against the PBF in roads/verify.py.
    for name,d in json.loads((ROAD/"summary.json").read_text())["sha256"].items():
        require(digest(ROAD/name)==d,"input table changed")
    sites = endpoints(rows("hospitals"))
    loc,links = project_raw(r,rows("nodes"),sites,rows("alternatives"))
    mapped = {case:sorted(links[x] for x in group)
              for case,group in scenarios(rows("reports"),rows("alternatives")).items()}
    # Preserve both mappings to allow paired comparisons without moving a site.
    require(digest(target)==h, "road file modified during scenario assignment")
    manifest = {"source":PBF_SHA256,"road":h,"vertices":len(r.osm),"edges":len(r.u),
                "sites":loc, "cases":mapped, "segment_count":len(links)}
    print("matched links",len(links),"sites",len(loc),flush=True)
    (LOCAL/"raw.json").write_text(json.dumps(manifest,indent=2,sort_keys=True)+"\n")


if __name__=="__main__":
    main()
