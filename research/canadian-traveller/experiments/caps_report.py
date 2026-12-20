"""Summarize distance caps after validating both evidence chains."""
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from statistics import fmean

from .advance import indicators
from .caps import (ARMS, PRIOR, PYTHON, candidate_hashes, check_row, inputs,
                   key, parse_receipt, read_hashed)
from .continuation_table import replay_manifest
from .directed import pairs_ok
from .fewer_report import match_candidates, pair_delta
from .study import LOCAL, ROOT
from .summarize import nearest, require


BASE = ("whole","double")
EXAMPLE = (49528,17512)


def join(data,older,source):
    for group in (data,older):
        pairs_ok(group,source["sites"],source["cases"])
    baseline = {key(r):r for r in older}
    for row in data:
        control = baseline.pop(key(row))
        check_row(row,control,source["sites"][row["t"]])
        for name in BASE:
            row[name] = control[name]
    require(not baseline,"missing earlier outcomes")


def summarize(data):
    optimum = [r["opt"] for r in data]
    baseline = [r["baseline"] for r in data]
    arms,pairs = {},{}
    for name in BASE+ARMS:
        group = [r[name] for r in data]
        a = indicators(group,optimum,baseline)
        require(a["finished"]==len(data),"guaranteed trip stranded")
        wc = max(data,key=lambda r:(Fraction(r[name]["cost"],r["opt"]),-r["s"],-r["t"]))
        worst = dict(s=wc["s"],t=wc["t"],opt=wc["opt"],**wc[name])
        visits = [p["query_visits"] for p in group]
        delta = pair_delta(data,name,"whole")
        a.update(worst=worst,found=sum(p["found"] for p in group),
                 query_visits_mean=fmean(visits),query_visits_p95=nearest(visits,95),
                 more_checks=delta["more"],same_checks=delta["same"],fewer_checks=delta["fewer"],
                 over_100=sum(p["queries"]>100 for p in group))
        a["local_closures"] = a["found"]-a["hits"]
        if name in ARMS:
            plans = [p["plans"] for p in group]
            a.update(first=Counter(str(seq[0]) for seq in plans),
                     plans=Counter(str(k) for seq in plans for k in seq),
                     replans=sum(len(seq)-1 for seq in plans),
                     changes=sum(x!=y for seq in plans for x,y in zip(seq,seq[1:])),
                     trips_with_cutoff=sum(p["cutoffs"]>0 for p in group),
                     trips_with_replan=sum(len(seq)>1 for seq in plans))
            for field in ("searches","cutoffs","planned"):
                a[field] = sum(p[field] for p in group)
        arms[name] = a
        if name!="cap200":
            pairs["cap200-"+name] = pair_delta(data,"cap200",name)
    return dict(arms=arms,paired=pairs,pairs=len(data))


def load(raw,runner=None):
    source,_,prior,meta = inputs(raw)
    folder = LOCAL/("caps-"+meta["view"])
    candidate = (None,None) if raw else candidate_hashes(meta)
    expected = dict(**meta,python=candidate[0],python_manifest=candidate[1])
    if not raw:
        expected["physical_calls"] = meta["logical_runs"]
    receipt,binary = replay_manifest(folder,meta["sites"],expected,runner)
    doc = (folder/"manifest.json").read_bytes()
    require(sha256(doc).hexdigest()==receipt,"changed manifest")
    info = json.loads(doc)
    calls = parse_receipt(info,meta["logical_runs"])
    data = []
    for t in meta["sites"]:
        target = folder/f"{t}.jsonl.gz"
        for row in read_hashed(target,info["targets"][target.name]):
            require(row["t"]==t,"wrong target archive")
            data.append(row)
    if not raw:
        match_candidates(data,read_hashed(PYTHON,candidate[0]))
    old = [{k:r[k] for k in PRIOR+BASE}
           for r in read_hashed(prior,meta["reference"])]
    join(data,old,source)
    require(replay_manifest(folder,meta["sites"],expected,binary)[0]==receipt,
            "changed outcomes")
    require(inputs(raw)[3]==meta and (raw or candidate_hashes(meta)==candidate),
            "changed controls")
    groups = defaultdict(list)
    examples = {}
    for row in data:
        groups[row["case"]].append(row)
        if (row["s"],row["t"])==EXAMPLE:
            examples[row["case"]] = row
    require(set(examples)==set(groups),"missing detail for long detour")
    return dict(runner=binary,manifest=receipt,view=meta["view"],physical_calls=calls,
                logical_runs=meta["logical_runs"],detour=examples,
                cases={k:summarize(rows) for k,rows in groups.items()})


def main():
    a = load(True)
    b = load(False,a["runner"])
    for report in (a,b):
        view = report["view"]
        print(view,report["logical_runs"],report["physical_calls"])
        for name in BASE+ARMS:
            row = report["cases"]["pool50"]["arms"][name]
            print(name,row["mean"],row["max"],row["queries_mean"],row["more_checks"])
        path = ROOT/"results"/("caps-"+view+".json")
        path.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")


if __name__=="__main__":
    main()
