"""Aggregate policy distances within journeys before comparing journeys."""
import argparse
from collections import Counter, defaultdict
import csv
import hashlib
import json
from pathlib import Path
from statistics import fmean, stdev

from .study import LOCAL, REPLICATES, ROOT, endpoints, rows, scenarios

NAMES = ("restart","replan","bridge","guarded")


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def nearest(values, percentile):
    return sorted(values)[(len(values)*percentile+99)//100-1]


def pair(row):
    data = {k:int(row[k]) for k in ("s","t","opt","clear","blocks","hit","switch")}
    data["directed"] = int(row["directed"]) if row["directed"] else None
    opt = data["opt"]
    require(opt >= data["clear"] > 0, "invalid offline distances")
    require(data["directed"] is None or data["directed"] >= opt, "direction optimum")
    for name in NAMES:
        runs = list(map(int,row[name].split()))
        n = REPLICATES if name=="bridge" or (name=="guarded" and data["switch"]) else 1
        require(len(runs)==n and min(runs)>=opt, "run count or cost")
        rev = int(row[name+"_reverse"])
        obs = int(row[name+"_observed"])
        require(0<=rev<=n and 0<=obs<=n*data["blocks"],"observation totals")
        # Centimetres times the replicate count. Avoid any floating tie decision.
        data[name] = dict(total=sum(runs)*(REPLICATES//n), maximum=max(runs),
                          lengths=runs*(REPLICATES//n), reverse=rev/n, seen=obs/n)
    return data


def describe(data):
    result = {"n": len(data)}
    if not data:
        return result
    for name in NAMES:
        scale = REPLICATES
        ratios = [p[name]["total"]/(scale*p["opt"]) for p in data]
        replicate_means = [fmean(p[name]["lengths"][j]/p["opt"] for p in data)
                           for j in range(REPLICATES)]
        worst = data[ratios.index(max(ratios))]
        result[name] = dict(
            mean=fmean(ratios),median=nearest(ratios,50),p95=nearest(ratios,95),
            max=max(ratios),max_pair=[worst["s"],worst["t"]],
            max_single=max(p[name]["maximum"]/p["opt"] for p in data),
            mean_excess_km=fmean(p[name]["total"]/scale-p["opt"] for p in data)/100000,
            exact=sum(p[name]["total"]==scale*p["opt"] for p in data),
            reverse_rate=fmean(p[name]["reverse"] for p in data),
            mean_observations=fmean(p[name]["seen"] for p in data),
            replicate_sd=stdev(replicate_means),
            replicate_mean_range=[min(replicate_means),max(replicate_means)])
    for a,b in (("guarded","restart"),("guarded","replan"),("guarded","bridge"),
                ("bridge","restart"),("bridge","replan")):
        gains = [p[b]["total"]-p[a]["total"] for p in data]
        result[f"{a}_vs_{b}"] = dict(wins=sum(x>0 for x in gains),
                                     losses=sum(x<0 for x in gains),ties=gains.count(0),
                                     mean_saved_km=fmean(gains)/REPLICATES/100000)
    return result


def read_view(directory, reversible):
    nodes = endpoints(rows("hospitals"))
    cases = scenarios(rows("reports"),rows("alternatives"))
    if reversible:
        kept = {i for i,r in enumerate(rows("edges")) if r["forward"]==r["reverse"]=="1"}
        cases = {a:b & kept for a,b in cases.items()}
    stats = json.loads((directory/"run.json").read_text())
    require(set(map(int,stats))==set(nodes), "target count")
    rows_by_case, hashes = defaultdict(list), {}
    for t in nodes:
        path = directory/f"target-{t}.csv"
        hashes[path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
        seen = set()
        with path.open(newline="") as f:
            for r in csv.DictReader(f):
                case,s = r["case"],int(r["s"])
                require(s!=t and s in nodes and int(r["t"])==t, "pair identity")
                require(case in cases and int(r["blocks"])==len(cases[case]),"scenario identity")
                require((case,s) not in seen, "repeated pair")
                seen.add((case,s))
                rows_by_case[case].append(r)
        require(len(seen)==len(cases)*(len(nodes)-1),"missing pair")
    meta = {field:sum(s.get(field,0) for s in stats.values())
            for field in ("replayed","calls","python_crosschecks","rows","switch_pairs")}
    result = {}
    for case,group in rows_by_case.items():
        data = [pair(r) for r in group if r["opt"]]
        n = len(data)
        require(all(not r["directed"] for r in group if not r["opt"]),"directed connectivity")
        if reversible:
            require(all(p["directed"]==p["opt"] and not any(p[a]["reverse"] for a in NAMES)
                        for p in data),"reversible graph violation")
        for p in data:
            if not p["hit"]:
                require(all(p[a]["total"]==REPLICATES*p["opt"]
                            for a in ("guarded","restart","replan")), "unblocked baseline")
            if not p["switch"]:
                require(p["guarded"]["total"]==p["replan"]["total"],"guard behavior")
            require(p["hit"] or p["opt"]==p["clear"],"missing observed failure")
        hit = [p for p in data if p["hit"]]
        raised = [p for p in data if p["opt"]>p["clear"]]
        directed = [p["directed"]/p["opt"] for p in data if p["directed"] is not None]
        result[case] = dict(blocks=len(cases[case]),pairs=len(group),disconnected=len(group)-n,
            initially_disconnected=sum(not r["clear"] for r in group),
            directed_disconnected=len(group)-len(directed),
            directed_mean=fmean(directed) if directed else None,
            directed_changed=sum(x>1 for x in directed),switches=sum(p["switch"] for p in data),
            mean_opt_km=fmean(p["opt"] for p in data)/100000 if data else None,
            all=describe(data),hit=describe(hit),raised=describe(raised))
    require(sum(r["all"]["n"] for r in result.values())*REPLICATES==
            meta["calls"]+meta["replayed"],"incomplete random draws")
    return dict(meta=meta, cases=result, hashes=hashes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path,default=LOCAL)
    parser.add_argument("--out",type=Path,default=ROOT/"results")
    args = parser.parse_args()
    report = {v:read_view(args.input/v,v=="reversible") for v in ("full","reversible")}
    args.out.mkdir(exist_ok=True,parents=True)
    (args.out/"summary.json").write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
    with (args.out/"policy.csv").open("w",newline="") as f:
        writer = None
        for view,runs in report.items():
            for case,record in runs["cases"].items():
                for subset in ("all","hit","raised"):
                    stat = record[subset]
                    if not stat["n"]:
                        continue
                    for name in NAMES:
                        row = dict(view=view,case=case,subset=subset,policy=name,n=stat["n"],
                                   **stat[name])
                        if writer is None:
                            writer = csv.DictWriter(f,fieldnames=list(row))
                            writer.writeheader()
                        writer.writerow(row)
    for view,runs in report.items():
        print(view, runs["meta"])
        for name,r in runs["cases"].items():
            print(name,r["blocks"],r["all"]["n"],r["hit"]["n"],r["raised"]["n"],
                  r["switches"], [round(r["all"][k]["mean"],6) for k in NAMES])


if __name__ == "__main__":
    main()
