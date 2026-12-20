"""Independently reproduce the five shared-report optima from archived proofs.

Run from the project root. Needs Python 3.11+ and a C++17 compiler.
No scientific libraries, optimization software, seeds or network required.
"""
import argparse
import csv
from pathlib import Path
import json
import subprocess
import sys

from experiments.deadline_audit.run import export_map,sites_and_hashes
from experiments.shared_audit.reference import ROOT,snapshot
from experiments.shared_audit.verify import _read,parse
from .model import RULES,require,MAP_SHA


STORE=ROOT/"experiments"/"results"/"shared"
MODES=("dedup","regroup","plan")


def combine(feasible,prices,previous):
    """Accept only matching lower and upper bounds on the same frozen index."""
    head=feasible["index"]
    require(prices["index"]==head and previous["index"]==head["index"],
            "different road inputs")
    panels=feasible["panels"]
    proofs=prices["proofs"]
    baseline=previous["prices"]
    require(set(proofs)==set(baseline)==set(RULES),"missing rule")
    require(set(panels)=={"none"}|{r+"-"+m for r in RULES for m in MODES},
            "incomplete fixed-list replay")
    start=panels["none"]
    require(start["rule"]=="none" and start["counts"]["reports"]==0
            and start["counts"]["trips"]==3660,"wrong no-report comparison")
    optima={}
    for rule in RULES:
        row=baseline[rule]
        require(row["total"]>=row["dedup"]>=row["regroup"]>=proofs[rule]["lower"],
                "inconsistent prior costs")
        for mode in MODES:
            checked=panels[rule+"-"+mode]
            counts=checked["counts"]
            expected=proofs[rule]["lower"] if mode=="plan" else row[mode]
            require(checked["rule"]==rule and counts["trips"]==3660 and
                    counts["failed"]==0 and counts["reports"]==expected,
                    "unmatched guarantee or lower bound")
        optima[rule]=proofs[rule]["lower"]
    values=list(optima.values())
    require(values==sorted(values,reverse=True),"inconsistent span ordering")
    return dict(index=head,panels=panels,proofs=proofs,previous=baseline,optima=optima)


def package(name):
    return STORE/(name+".json.gz")


def read(name,digest):
    raw,actual=_read(package(name))
    require(actual==digest,"changed input")
    return parse(raw)


def compare(doc,baseline,folder):
    """Connect every cost comparison to its actual list of physical intervals."""
    rows={}
    with (folder/"trips.csv").open("w",newline="",encoding="ascii") as out:
        writer=csv.writer(out,lineterminator="\n")
        writer.writerow(("rule","purchase","s","t","direct_cm","clear_cm"))
        for label,item in doc["panels"].items():
            content=read(label,item["digest"])
            rule=item["rule"]
            mode=label.split("-")[-1]
            if mode in ("dedup","regroup"):
                require(content["reports"]==baseline[rule][mode],
                        "different report list for prior routes")
            for s,t,d,w,_ in sorted(content["trips"]):
                writer.writerow((rule,mode,s,t,d,w))
                require(rows.setdefault((s,t),d)==d,"inconsistent direct distance")
    with (folder/"reports.csv").open("w",newline="",encoding="ascii") as out:
        writer=csv.writer(out,lineterminator="\n")
        writer.writerow(("rule","chain","first_segment_index","segment_count"))
        for rule in RULES:
            key=rule+"-plan"
            for row in read(key,doc["panels"][key]["digest"])["reports"]:
                writer.writerow([rule,*row])


def replay(folder,cache,export):
    """Regenerate the map export and call the independent command-line tools."""
    def invoke(name,more):
        print("Checking",name,flush=True)
        path=folder/(name+".json")
        command=[sys.executable,"-B","-m","experiments.shared_audit."+name,
                 "--map",export,"--cache",cache,*more]
        if name!="reference":
            command.extend(["--receipt",path])
        with (folder/(name+".log")).open("wb") as log:
            subprocess.run(command,check=True,cwd=ROOT,stdout=log)
        if name!="reference":
            return parse(path.read_bytes())

    if export is None:
        export=folder/"map.txt"
        export_map("original",sites_and_hashes("original")[0],export)
    require(snapshot(export)==MAP_SHA,"map hash")
    if not (cache/"index.json").exists():
        invoke("reference",[])
    check_plans=["--plan","none","none",package("none")]
    check_bounds=[]
    for r in RULES:
        for m in MODES:
            label=r+"-"+m
            check_plans.extend(["--plan",label,r,package(label)])
        check_bounds.extend(["--proof",r,package(r+"-lower")])
    previous=invoke("recount",["--baseline",package("baseline")])
    feasible=invoke("verify",check_plans)
    prices=invoke("thresholds",check_bounds)
    result=combine(feasible,prices,previous)
    prior=read("baseline",previous["baseline"])
    for r in RULES:
        require(snapshot(package(r+"-lower"))==result["proofs"][r]["digest"],
                "changed proof input")
    result["inputs"]={"baseline":previous["baseline"],"archives":previous["manifests"]}
    result["sources"]={k:v for x in (previous,feasible,prices) for k,v in x["sources"].items()}
    compare(result,prior,folder)
    (folder/"summary.json").write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print("Verified optimal report counts",result["optima"],flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,required=True)
    parser.add_argument("--cache",type=Path)
    parser.add_argument("--map",type=Path)
    args=parser.parse_args()
    folder=args.out.resolve()
    folder.mkdir(exist_ok=True,parents=True)
    cache=args.cache.resolve() if args.cache else folder/"cache"
    replay(folder,cache,args.map.resolve() if args.map else None)


if __name__=="__main__":
    main()
