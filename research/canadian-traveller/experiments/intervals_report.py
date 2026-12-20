"""Verify the reporting ranges, then compare fixed budgets on the same trips."""
import argparse
from collections import Counter, defaultdict
import csv
from fractions import Fraction as F
from hashlib import sha256
import io
import json
from pathlib import Path
from statistics import fmean

from . import budgets, deadlines
from .budgets_report import POINTS, summarize
from .deadline_audit.run import unique_fields
from .deadlines_report import _read, check_paths
from .intervals import CAPS, OUT, compare_ranges, inputs, validate_target
from .raw import digest
from .study import ROOT
from .summarize import nearest, require


RANGES={0:"segment",10000:"100m",25000:"250m",50000:"500m",None:"full"}


def decode(raw):
    return json.loads(raw,object_pairs_hook=unique_fields)


def check(actual,expected,reason):
    """Reject booleans or floats substituted for integer evidence."""
    require(json.dumps(actual,sort_keys=True,allow_nan=False)==
            json.dumps(expected,sort_keys=True,allow_nan=False),reason)


def subset(receipt,expected,reason):
    require(expected.keys()<=receipt.keys(),reason)
    check({k:receipt[k] for k in expected},expected,reason)


def key(r):
    return r["s"],r["t"]


def index(rows):
    data={key(r):r for r in rows}
    require(data and len(rows)==len(data),"empty or repeated trip")
    return data


def compare_sets(before,after):
    old,new=index(before),index(after)
    require(old.keys()==new.keys(),"trip mismatch")
    for k,r in new.items():
        compare_ranges(old[k],r)
        require(all(old[k][f]>=r[f] for f in ("surcharge","floor","base")),
                "increasing costs with wider reach")


def at(row,budget):
    return next((p["length"] for p in reversed(row["plans"]) if p["checks"]<=budget),None)


def paired(before,after,budget):
    """Cohort of all trips feasible at this budget with single-segment checks."""
    old,new=index(before),index(after)
    require(old.keys()==new.keys() and budget in POINTS,"different trips or budget")
    common=[]
    added=0
    for k,r in old.items():
        left=at(r,budget)
        right=at(new[k],budget)
        require(r["opt"]==new[k]["opt"],"distance mismatch")
        if left is None:
            added+=right is not None
            continue
        require(right is not None and right<=left,"lost feasible score")
        common.append((r["opt"],left,right))
    saved=[(l-r)/100000 for _,l,r in common]
    return dict(common=len(common),new=added,neither=len(old)-len(common)-added,
                shorter=sum(x>0 for x in saved),
                mean_ratio_before=fmean(F(l,d) for d,l,_ in common) if common else None,
                mean_ratio_after=fmean(F(r,d) for d,_,r in common) if common else None,
                mean_km_saved=fmean(saved) if saved else None,
                p95_km_saved=nearest(saved,95) if saved else None)


def totals(rows):
    return dict(rows=len(rows),plans=sum(len(r["plans"]) for r in rows),
                checks=sum(a["checks"] for r in rows for a in r["plans"]),
                minimum=sum(r["plans"][0]["checks"] for r in rows),
                length=sum(r["plans"][0]["length"] for r in rows),
                **{k:sum(r[k] for r in rows) for k in ("base","floor","surcharge")})


def audit_totals(rows,variants):
    require(set(variants)=={str(c or "full") for c in CAPS},"missing ranges")
    result=Counter()
    for cap in CAPS:
        group=[r for r in rows if r["cap"]==cap]
        actual=variants[str(cap or "full")]
        expected=dict(totals(group),labels=sum(r["labels"] for r in group),
                      steps=sum(len(p["path"]) for r in group for p in r["plans"]))
        subset(actual,expected,"variant totals differ")
        require(set(actual)==set(expected)|{"passes","search_labels","raw_ids"} and
                all(type(x) is int and x>=0 for x in actual.values()) and
                actual["passes"]>=actual["rows"] and
                actual["search_labels"]>=actual["passes"]+actual["plans"] and
                actual["raw_ids"]>=actual["checks"],"inconsistent replay counts")
        result.update(actual)
    return dict(result)


def describe(rows,segment):
    prices=[r["plans"][0]["checks"] for r in rows]
    old=index(segment)
    delta=[r["plans"][0]["length"]-old[key(r)]["plans"][0]["length"] for r in rows]
    minimum=dict(total=sum(prices),zero=prices.count(0),one=prices.count(1),
                 median=nearest(prices,50),mean=fmean(prices),
                 p95=nearest(prices,95),maximum=max(prices),
                 improved=sum(r["plans"][0]["checks"]<old[key(r)]["plans"][0]["checks"]
                              for r in rows),
                 longer_than_segment_optimum=sum(x>0 for x in delta),
                 shorter_than_segment_optimum=sum(x<0 for x in delta),
                 at_floor=sum(a==r["floor"] for a,r in zip(prices,rows,strict=True)))
    return dict(totals=totals(rows),minimum=minimum,
                fixed={str(b):summarize(rows,b,False) for b in POINTS},
                additional={str(b):summarize(rows,b,True) for b in POINTS},
                vs_segment={str(b):paired(segment,rows,b) for b in POINTS})


def match_scores(rows,raw,hashes):
    lines=raw.splitlines(keepends=True)
    require(len(lines)==len(rows),"wrong independent score count")
    by_target=defaultdict(sha256)
    for r,line in zip(sorted(rows,key=lambda r:(r["t"],r["s"],CAPS.index(r["cap"]))),
                      lines,strict=True):
        expected={k:r[k] for k in ("s","t","cap","opt","mandatory","surcharge","base","floor")}
        expected["scores"]=[[a["checks"],a["length"]] for a in r["plans"]]
        check(decode(line),expected,"independent scores or ordering differ")
        by_target[str(r["t"])].update(line)
    check({k:h.hexdigest() for k,h in by_target.items()},hashes,"target score hash mismatch")


def table(rows):
    text=io.StringIO()
    out=csv.writer(text,lineterminator="\n")
    out.writerow(["s","t","range","opt_cm","base","floor","checks","clear_cm"])
    for r in sorted(rows,key=lambda r:(key(r),tuple(RANGES).index(r["cap"]))):
        for item in r["plans"]:
            out.writerow([r["s"],r["t"],RANGES[r["cap"]],r["opt"],r["base"],r["floor"],
                          item["checks"],item["length"]])
    return text.getvalue().encode("ascii")


def check_baseline(r,old):
    first,last=r["plans"][0],r["plans"][-1]
    require(0<=r["floor"]<=first["checks"]<=last["checks"]<=r["base"],
            "impossible individual price counts")
    require(all(r[k]==old[k] for k in ("s","t","opt","mandatory")) and
            r["base"]==old["base"]["2"]["checks"] and
            r["floor"]==old["best"]["arrival"]["checks"] and
            all(first[k]==old["best"]["2"][k] for k in ("length","checks")),
            "individual prices or distance differ from original archive")


def individual(sites,meta,arcs):
    """Join each original unit-cost archive row to its audited score tables."""
    root=budgets.folder(True)
    manifest=(root/"manifest.json").read_bytes()
    archive=decode(manifest)
    targets=archive.pop("targets")
    check(archive,budgets.inputs(True)[1],"different individual conditions")
    check(archive["info"],meta["info"],"different underlying model")
    require(set(targets)==set(map(str,sites)),"missing individual targets")
    rows={}
    for t in sorted(sites):
        info=targets[str(t)]
        chunk=_read(root/f"{t}.jsonl.gz",info["digest"])
        require(len(chunk)==len(sites)-1,"wrong individual trip count")
        for r in chunk:
            budgets.validate(r)
            require(r["s"] in sites and r["t"]==t and key(r) not in rows,
                    "unexpected single-segment trip")
            check_paths(r,arcs,sites)
            shrink(r)
            rows[key(r)]=r
        check(info,dict(digest=info["digest"],labels=sum(r["labels"] for r in chunk),
                        plans=sum(len(r["plans"]) for r in chunk)),"bad individual totals")

    def prior(name):
        path=ROOT/"results"/(name+"-original")
        raw=path.with_suffix(".csv").read_bytes()
        doc=decode(path.with_suffix(".json").read_bytes())
        require(doc["view"]=="original" and doc["table"]==sha256(raw).hexdigest() and
                doc["pairs"]==len(rows),"different individual scores")
        return doc,csv.reader(io.StringIO(raw.decode("ascii")))
    budget,values=prior("budgets")
    single,baseline=prior("deadlines")
    bindings=dict(manifest=sha256(manifest).hexdigest(),previous=single["manifest"],
                  protocol=archive["study"],replay=digest(root/"witnesses.json"))
    subset(budget,bindings,"individual verification does not apply")
    require(single["protocol"]==meta["info"]["protocol"] and
            digest(deadlines.folder(True)/"manifest.json")==single["manifest"],
            "different original study")
    require(next(values)==["s","t","opt_cm","checks","clear_cm"],"unexpected score columns")
    expected=[[str(i) for i in (*k,r["opt"],a["checks"],a["length"])]
              for k,r in sorted(rows.items()) for a in r["plans"]]
    require(list(values)==expected and budget["matched_points"]==len(expected),
            "different audited frontier")
    require(next(baseline)==["s","t","g","opt_cm","mandatory","base","best","clear_cm"],
            "unexpected deadline columns")
    pending={(s,t,g) for s,t in rows for g in deadlines.RATIOS}
    for s,t,g,d,m,base,best,w in baseline:
        k=int(s),int(t)
        require((*k,g) in pending,"unexpected deadline trip")
        pending.remove((*k,g))
        r=rows[k]
        require((r["opt"],r["mandatory"])==(int(d),int(m)),"different underlying route")
        if g=="2":
            a=r["plans"][0]
            require((a["checks"],a["length"])==(int(best),int(w)),"old minimum mismatch")
            r.update(cap=0,base=int(base),surcharge=int(m))
        if g=="arrival":
            r["floor"]=int(best)
    old=deadlines.folder(True)
    blob=(old/"manifest.json").read_bytes()
    require(sha256(blob).hexdigest()==bindings["previous"],"changed original archive")
    previous=decode(blob)["targets"]
    require(set(previous)==set(targets),"inconsistent underlying targets")
    for t in sorted(sites):
        chunk=_read(old/f"{t}.jsonl.gz",previous[str(t)]["digest"])
        by_trip=index(chunk)
        require(by_trip.keys()=={(s,t) for s in sites if s!=t},"old trip mismatch")
        for k,item in by_trip.items():
            deadlines.check_metadata(item)
            check_baseline(rows[k],item)
    require(not pending and digest(root/"manifest.json")==bindings["manifest"],
            "individual study incomplete or changed")
    return list(rows.values()),dict(**bindings,table=budget["table"],deadlines=single["table"],
                                    exported=budget["exported"])


def shrink(row):
    """Path IDs dominate memory. Keep the objective pair after a local walk check."""
    row["plans"]=[dict(checks=p["checks"],length=p["length"]) for p in row["plans"]]


def load(audit):
    _,meta=inputs()
    net,roads,sites,frozen=deadlines.network(True)
    check(frozen,meta["info"],"changed map inputs")
    manifest=(OUT/"manifest.json").read_bytes()
    info=decode(manifest)
    targets=info.pop("targets")
    chains=roads.describe()
    check(info,dict(**meta,chains=chains),"different interval experiment")
    require(set(targets)==set(map(str,sites)),"incomplete interval study")
    arcs=[{e:(v,w,len(roads.chains[e])) for v,w,e in steps} for steps in net.out]
    segment,prior=individual(sites,meta,arcs)

    raw=(audit/"interval-audit.json").read_bytes()
    control=decode(raw)
    scores=(audit/"interval-scores.jsonl").read_bytes()
    require(len(sites)>1 and set(control["targets"])==set(targets) and
            set(control["variants"])=={str(c or "full") for c in CAPS},"incomplete audit")
    expected=dict(view=frozen["view"],ratio=meta["ratio"],extra=meta["extra"],
                  caps=meta["caps"],study=meta["study"],manifest=sha256(manifest).hexdigest(),
                  sites=sorted(sites),protocol=frozen["protocol"],
                  runner=digest(audit/"verify"),maps=frozen["maps"],
                  exported=prior["exported"],vertices=chains["vertices_sha256"],
                  chains=chains,scores=sha256(scores).hexdigest(),pairs=len(segment))
    subset(control,expected,"different audit inputs")
    require(digest(audit/"map.txt")==expected["exported"] and
            digest(audit/"vertices.txt")==expected["vertices"],"changed audit map")
    rows=[]
    hashes={}
    sums={k:Counter() for k in control["variants"]}
    for t in sorted(sites):
        receipt=targets[str(t)]
        chunk=_read(OUT/f"{t}.jsonl.gz",receipt["digest"])
        actual=validate_target(chunk,sites,t)
        check(receipt,dict(**actual,digest=receipt["digest"]),"bad trip archive metrics")
        audit_target=control["targets"][str(t)]
        subset(audit_target,dict(target=t,digest=receipt["digest"],pairs=len(sites)-1,
                                 rows=len(chunk),plans=actual["plans"],checks=actual["reports"],
                                 labels=actual["labels"]),"different audited archive")
        variants=audit_target["variants"]
        subset(audit_target,audit_totals(chunk,variants),"wrong target totals")
        for name,counts in variants.items():
            sums[name].update(counts)
        hashes[str(t)]=audit_target["scores"]
        for r in chunk:
            check_paths({k:v for k,v in r.items() if k!="base"},arcs,sites)
            shrink(r)
        rows.extend(chunk)
    match_scores(rows,scores,hashes)
    check(control["variants"],sums,"different aggregate variants")
    combined=Counter()
    for counts in sums.values():
        combined.update(counts)
    total=dict(combined)
    subset(control,total,"different totals")

    by_cap={0:segment}
    last=segment
    for cap in CAPS:
        group=[r for r in rows if r["cap"]==cap]
        subset(control["variants"][str(cap or "full")],totals(group),"different variant totals")
        compare_sets(last,group)
        if last is not segment:
            compare_sets(segment,group)
        by_cap[cap]=last=group
    summary={RANGES[cap]:describe(group,segment) for cap,group in by_cap.items()}
    csv_data=table(rows+segment)
    report=dict(**expected,prior=prior,totals=total,labels=sum(r["labels"] for r in rows),
                audit=sha256(raw).hexdigest(),table=sha256(csv_data).hexdigest(),groups=summary)
    require(inputs()[1]==meta and digest(OUT/"manifest.json")==expected["manifest"] and
            digest(audit/"interval-audit.json")==report["audit"] and
            digest(audit/"interval-scores.jsonl")==expected["scores"],"evidence changed")
    return report,csv_data


def main(audit):
    result,data=load(audit)
    print("Verified",result["totals"])
    for name,g in result["groups"].items():
        print(name,"minima",g["minimum"])
        for b,r in g["fixed"].items():
            p=g["vs_segment"][b]
            print(b,r["feasible"],r["mean_ratio"],p["common"],p["mean_ratio_after"],
                  p["shorter"],p["mean_km_saved"])
    (ROOT/"results"/"intervals.json").write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    (ROOT/"results"/"intervals.csv").write_bytes(data)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("audit",type=Path,help="full independent interval_audit output")
    main(cli.parse_args().audit)
