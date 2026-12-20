"""Check all archive files and report the one-closure distance tradeoff."""
import csv
from fractions import Fraction as F
import gzip
from hashlib import sha256
import io
import json
from statistics import fmean

from .deadline_audit.run import unique_fields
from .deadlines import (RATIOS, check_metadata, folder, network, sources)
from .study import ROOT
from .summarize import nearest, require


def validate_rows(rows,sites):
    require(len(sites)>1 and all(type(s) is int and s>=0 for s in sites) and
            len(sites)==len(set(sites)),"invalid sites")
    unseen = {(s,t) for s in sites for t in sites if s!=t}
    for row in rows:
        check_metadata(row)
        key = row["s"],row["t"]
        require(key in unseen,"duplicate or unexpected trip")
        unseen.remove(key)
    require(not unseen,"incomplete trip coverage")


def summarize(rows):
    """All means are unweighted over ordered pairs. Lengths are centimetres."""
    result = {}
    for arm in RATIOS:
        a = [r["base"][arm]["checks"] for r in rows]
        b = [r["best"][arm]["checks"] for r in rows]
        d = [r["best"][arm]["length"]-r["opt"] for r in rows]
        ratios = [F(r["best"][arm]["length"],r["opt"]) for r in rows]
        lower = [r["best"]["arrival"]["checks"] for r in rows]
        delta = [x-y for x,y in zip(a,b)]
        def detail(i):
            return dict(s=rows[i]["s"],t=rows[i]["t"],opt=rows[i]["opt"],
                        checks=b[i],baseline=a[i],floor=lower[i],
                        length=d[i]+rows[i]["opt"])
        def peak(key):
            i = max(range(len(rows)),key=lambda i:(key[i],-rows[i]["s"],-rows[i]["t"]))
            return detail(i)
        result[arm] = dict(
            n=len(rows),baseline_total=sum(a),baseline_zero=a.count(0),
            baseline_max=max(a),baseline_p95=nearest(a,95),total=sum(b),
            improved=sum(x>0 for x in delta),same=delta.count(0),
            improved_at_clear=sum(x>0 and y==0 for x,y in zip(delta,d)),
            longer=sum(x>0 for x in d),at_floor=sum(x==y for x,y in zip(b,lower)),
            zero=b.count(0),one=b.count(1),two=b.count(2),over_ten=sum(x>10 for x in b),
            mean=fmean(b),max=max(b),p95=nearest(b,95),median=nearest(b,50),
            mean_ratio=fmean(ratios),p95_ratio=float(nearest(ratios,95)),
            median_ratio=float(nearest(ratios,50)),max_ratio=float(max(ratios)),
            over_125=sum(c>F(5,4) for c in ratios),over_150=sum(c>F(3,2) for c in ratios),
            mean_extra_km=fmean(d)/100000,p95_extra_km=nearest(d,95)/100000,
            worst_checks=peak(b),worst_ratio=peak(ratios),largest_saving=peak(delta),
            longest_extra=peak(d),labels=sum(r["labels"][arm] for r in rows))
    return result


def _read(path,expected):
    chunk = path.read_bytes()
    require(sha256(chunk).hexdigest()==expected,"changed trip file")
    return [json.loads(line,object_pairs_hook=unique_fields) for line in gzip.decompress(chunk).splitlines()]


def _table(rows):
    text = io.StringIO()
    out = csv.writer(text,lineterminator="\n")
    out.writerow(["s","t","g","opt_cm","mandatory","base","best","clear_cm"])
    for row in sorted(rows,key=lambda r:(r["s"],r["t"])):
        for arm in RATIOS:
            item = row["best"][arm]
            out.writerow([row["s"],row["t"],arm,row["opt"],row["mandatory"],
                          row["base"][arm]["checks"],item["checks"],item["length"]])
    return text.getvalue().encode("ascii")


EMPTY = sha256(b"").hexdigest()


def check_paths(row,arcs,sites):
    """Validate each simple walk and physical width on the parsed map."""
    cache = {}
    groups = (row["plans"],) if "plans" in row else (row["base"].values(),row["best"].values())
    for group in groups:
        for item in group:
            route = tuple(item["path"])
            if route not in cache:
                u = sites[row["s"]]
                seen,length,width = {u},0,0
                for e in route:
                    step = arcs[u].get(e)
                    require(step is not None and step[0] not in seen,"illegal path")
                    u,w,n = step
                    length += w
                    width += n
                    seen.add(u)
                require(u==sites[row["t"]],"wrong endpoint")
                cache[route] = length,width
            length,width = cache[route]
            require(length==item["length"] and item["checks"]+row["mandatory"]<=width
                    and (item["checks"]==0)==(item["digest"]==EMPTY),
                    "inconsistent walk length, charge or digest")
    if "base" in row:
        return cache[tuple(row["base"]["1"]["path"])][1]


def load(raw):
    root = folder(raw)
    manifest = root/"manifest.json"
    archive = manifest.read_bytes()
    data = json.loads(archive,object_pairs_hook=unique_fields)
    net,roads,sites,meta = network(raw)
    require(data.keys()==set(meta)|{"targets","chains"} and
            all(data[k]==v for k,v in meta.items()),"metadata mismatch")
    require(data["chains"]==(roads.describe() if raw else None),"unexpected map")
    targets = data["targets"]
    require(set(targets)==set(map(str,sites)),"incomplete target index")
    rows = []
    for t in sorted(sites):
        info = targets[str(t)]
        require(set(info)=={"digest","labels","fallbacks","states","cuts"} and
                all(type(v) is int and v>=0 for k,v in info.items() if k!="digest"),
                "invalid metrics")
        chunk = _read(root/f"{t}.jsonl.gz",info["digest"])
        validate = [r for r in chunk if r.get("t")==t]
        require(len(validate)==len(chunk)==len(sites)-1,"wrong target file")
        for row in chunk:
            check_metadata(row)
        require(info["labels"]==sum(sum(r["labels"].values()) for r in chunk) and
                info["fallbacks"]==sum(r["fallbacks"] for r in chunk),"wrong sums")
        rows.extend(chunk)
    validate_rows(rows,list(sites))
    require(manifest.read_bytes()==archive and sources(raw)[1]==meta,"input drift")
    table = _table(rows)
    by_pair = {(r["s"],r["t"]):r["opt"] for r in rows}
    m = data["chains"]["raw_edges"] if raw else len(net.graph.edges)
    totals = {k:sum(item[k] for item in targets.values())
              for k in ("labels","fallbacks","states","cuts")}
    arcs = [{e:(v,w,len(roads.chains[e]) if raw else 1) for v,w,e in steps}
            for steps in net.out]
    base_macro_steps = sum(len(r["base"]["1"]["path"]) for r in rows)
    base_physical_steps = sum(check_paths(r,arcs,sites) for r in rows)
    excluded = sum(r["mandatory"] for r in rows)
    report = dict(view=meta["view"],manifest=sha256(archive).hexdigest(),
                  protocol=meta["protocol"],table=sha256(table).hexdigest(),
                  pairs=len(rows),links=m,excluded=excluded,base_macro_steps=base_macro_steps,
                  base_physical_steps=base_physical_steps,
                  feasible_worlds=(m+1)*len(rows)-excluded,totals=totals,
                  chains=data["chains"],arms=summarize(rows))
    return report,by_pair,table


def main():
    studies = [load(raw) for raw in (True,False)]
    require(studies[0][1]==studies[1][1],"different clear distances between graphs")
    for report,_,table in studies:
        name = report["view"]
        print(name,report["totals"],report["feasible_worlds"])
        print("cap baseline best zero improved at-floor mean-length-ratio max-length-ratio")
        for k,item in report["arms"].items():
            print(k,*(item[f] for f in ("baseline_total","total","zero","improved","at_floor",
                                        "mean_ratio","max_ratio")))
        path = ROOT/"results"/("deadlines-"+name)
        path.with_suffix(".json").write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
        path.with_suffix(".csv").write_bytes(table)


if __name__=="__main__":
    main()
