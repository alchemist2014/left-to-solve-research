"""Verify the budget study against the independent time-first search."""
import argparse
from collections import defaultdict
import csv
from fractions import Fraction
from hashlib import sha256
import io
import json
from pathlib import Path
import re
from statistics import fmean

from .deadline_audit.run import unique_fields
from .budgets import EXTRA, folder, inputs, validate
from .deadlines import folder as single_folder, network
from .deadlines_report import _read, check_paths
from .raw import digest
from .study import ROOT
from .summarize import nearest, require


POINTS = (0,1,2,5,10,20)


def nondominated(points):
    ans = []
    for q,w in sorted(points):
        if not ans or ans[-1][1]>w:
            ans.append((q,w))
    return ans


def summarize(rows,budget,relative):
    selected = []
    for r in rows:
        base = r["plans"][0]
        allowance = budget+base["checks"] if relative else budget
        require(allowance<=base["checks"]+EXTRA or r["plans"][-1]["length"]==r["opt"],
                "budget exceeds the recorded frontier")
        if base["checks"]<=allowance:
            plan = next(p for p in reversed(r["plans"]) if p["checks"]<=allowance)
            selected.append((r["opt"],base,plan))
    n = len(selected)
    def avg(a):
        return fmean(a) if n else None
    def percentile(a):
        return float(nearest(a,95)) if n else None
    ratios = [Fraction(p["length"],d) for d,_,p in selected]
    checks = [p["checks"] for _,_,p in selected]
    delta = [(p["length"]-d)/100000 for d,_,p in selected]
    return dict(feasible=n,infeasible=len(rows)-n,shortest=ratios.count(1),
                shorter=sum(p["length"]<b["length"] for _,b,p in selected),
                mean_ratio=avg(ratios),p95_ratio=percentile(ratios),
                max_ratio=float(max(ratios)) if n else None,
                over_125=sum(v>Fraction(5,4) for v in ratios),
                mean_extra_km=avg(delta),p95_extra_km=percentile(delta),
                mean_checks=avg(checks),p95_checks=nearest(checks,95) if n else None,
                mean_added_checks=avg(p["checks"]-b["checks"] for _,b,p in selected),
                mean_minimum_ratio=avg(b["length"]/d for d,b,_ in selected),
                mean_km_saved=avg((b["length"]-p["length"])/100000 for _,b,p in selected))


def reference(audit,meta,chains,old_targets,exported):
    info = meta["info"]
    view = info["view"]
    control = json.loads((audit/f"{view}-audit.json").read_bytes(),object_pairs_hook=unique_fields)
    require(control["exported_sha256"]==exported,"different audit graphs")
    require(control["subset"] is False and control["view"]==view and
            control["maps"]==info["maps"] and control["protocol"]==info["protocol"] and
            control["chains"]==chains and set(control["targets"])==set(map(str,info["sites"])),
            "invalid comparison inputs")
    for key,t in control["targets"].items():
        require(t["digest"]==old_targets[key]["digest"] and
                type(t["target"]) is int and t["target"]==int(key) and
                type(t["pairs"]) is int and t["pairs"]==len(old_targets)-1,
                "audit used a different preceding archive")
    raw = (audit/f"{view}-frontier.csv").read_bytes()
    h = sha256(raw).hexdigest()
    require(h==control["frontier_sha256"],"different comparison CSV")
    reader = csv.DictReader(io.StringIO(raw.decode("ascii")))
    require(reader.fieldnames==["s","t","checks","length"],"wrong evidence keys")
    pairs = defaultdict(list)
    for item in reader:
        require(set(item)==set(reader.fieldnames) and all(v and v.isdecimal() for v in item.values()),
                "invalid fields")
        s,t,q,w = (int(item[f]) for f in reader.fieldnames)
        require(q>=0 and w>0,"invalid score")
        pairs[s,t].append((q,w))
    return dict(pairs),h


def compare(row,old,points):
    require(all(row[k]==old[k] for k in ("s","t","opt","mandatory")),
            "inconsistent map, endpoints or distances")
    require(points and points[0]==(old["base"]["2"]["checks"],row["opt"]) and
            all(a>q>=0 and b<=w<=2*row["opt"] for (a,b),(q,w) in zip(points,points[1:])),
            "unexpected optimizer order")
    points = nondominated(points)
    prior = old["best"]["2"]
    require(points and points[0]==(prior["checks"],prior["length"]) and
            points[-1][1]==row["opt"],"wrong reference endpoints")
    restricted = [(q,w) for q,w in points if q<=points[0][0]+EXTRA]
    require(restricted==[(a["checks"],a["length"]) for a in row["plans"]],
            "missing, extra or different Pareto point")


def load(raw,audit):
    _,meta = inputs(raw)
    net,roads,sites,frozen = network(raw)
    require(frozen==meta["info"],"changed map inputs")
    view = frozen["view"]
    doc = (folder(raw)/"manifest.json").read_bytes()
    info = json.loads(doc,object_pairs_hook=unique_fields)
    targets = info.pop("targets")
    require(info==meta and set(targets)==set(map(str,sites)),"incomplete budget sweep")
    original = (single_folder(raw)/"manifest.json").read_bytes()
    single = json.loads(original,object_pairs_hook=unique_fields)
    old_targets = single.pop("targets")
    chains = single.pop("chains")
    require(single==frozen and set(old_targets)==set(targets) and
            chains==(roads.describe() if raw else None),"wrong single study")
    replay_bytes = (folder(raw)/"witnesses.json").read_bytes()
    replay = json.loads(replay_bytes,object_pairs_hook=unique_fields)
    require(type(replay["runner"]) is str and re.fullmatch("[a-f0-9]{64}",replay["runner"]),
            "invalid verifier digest")
    require(replay["view"]==view and replay["manifest"]==sha256(doc).hexdigest(),
            "ordered check replay uses a different manifest")
    reference_scores,h = reference(audit,meta,chains,old_targets,replay["exported"])
    arcs = [{e:(v,w,len(roads.chains[e]) if raw else 1) for v,w,e in steps}
            for steps in net.out]
    rows = []
    all_points = sum(len(nondominated(v)) for v in reference_scores.values())
    for t in sorted(sites):
        receipt = targets[str(t)]
        fname = f"{t}.jsonl.gz"
        data = _read(folder(raw)/fname,receipt["digest"])
        old = _read(single_folder(raw)/fname,old_targets[str(t)]["digest"])
        prior = {r["s"]:r for r in old}
        require(len(data)==len(prior)==len(old)==len(sites)-1 and set(prior)==set(sites)-{t},
                "wrong sources")
        for r in data:
            validate(r)
            s = r["s"]
            require(r["t"]==t and s in prior and (s,t) in reference_scores,"wrong pair")
            compare(r,prior.pop(s),reference_scores.pop((s,t)))
            check_paths(r,arcs,sites)
        for k,expected in (("labels",sum(r["labels"] for r in data)),
                           ("plans",sum(len(r["plans"]) for r in data))):
            require(type(receipt[k]) is int and receipt[k]==expected,"wrong totals")
        rows.extend(data)
    require(not reference_scores and inputs(raw)[1]==meta and
            digest(folder(raw)/"manifest.json")==sha256(doc).hexdigest() and
            digest(single_folder(raw)/"manifest.json")==sha256(original).hexdigest(),
            "unexpected comparisons or changed archive")
    require(len(rows)==replay["pairs"] and
            sum(len(r["plans"]) for r in rows)==replay["plans"] and
            sum(a["checks"] for r in rows for a in r["plans"])==replay["checks"],
            "replay totals mismatch")
    text = io.StringIO()
    writer = csv.writer(text,lineterminator="\n")
    writer.writerow(["s","t","opt_cm","checks","clear_cm"])
    for r in sorted(rows,key=lambda row:(row["s"],row["t"])):
        for item in r["plans"]:
            writer.writerow([r["s"],r["t"],r["opt"],item["checks"],item["length"]])
    table = text.getvalue().encode("ascii")
    summary = dict(view=view,protocol=meta["study"],manifest=sha256(doc).hexdigest(),
                   replay=sha256(replay_bytes).hexdigest(),runner=replay["runner"],
                   previous=sha256(original).hexdigest(),reference=h,
                   verified_queries=replay["checks"],exported=replay["exported"],
                   table=sha256(table).hexdigest(),pairs=len(rows),all_points=all_points,
                   labels=sum(r["labels"] for r in rows),
                   matched_points=sum(len(r["plans"]) for r in rows))
    for key in ("additional","fixed"):
        summary[key] = {str(b):summarize(rows,b,key=="additional") for b in POINTS}
    return summary,table


def main(audit):
    reports = [load(raw,audit) for raw in (True,False)]
    runners = {r["runner"] for r,_ in reports}
    require(len(runners)==1,"different replay binaries")
    for report,table in reports:
        view = report["view"]
        print(view,report["matched_points"],"verified")
        for group in ("additional","fixed"):
            for b,r in report[group].items():
                print(group,b,r["feasible"],r["mean_checks"],r["mean_ratio"],r["mean_km_saved"])
        path = ROOT/"results"/("budgets-"+view)
        path.with_suffix(".json").write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
        path.with_suffix(".csv").write_bytes(table)


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("audit",type=Path,help="directory of deadline_audit comparison files")
    main(cli.parse_args().audit)
