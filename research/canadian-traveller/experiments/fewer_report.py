"""Report all predeclared groups and reconcile the 58,800 pilot records."""
from collections import defaultdict
import csv
import gzip
from hashlib import sha256
import io
import json
from statistics import fmean, median

from ctp.certified import PRICES
from .advance import indicators
from .advance_replay import records
from .continuation_table import replay_manifest
from .directed import pairs_ok
from .fewer import controls, key, validate_runs, LIMIT, PILOT, PYTHON, PYMETA
from .raw import digest
from .run_study import check_manifest
from .study import LOCAL, ROOT
from .summarize import nearest, require


PILOT_DIR = ROOT/"pilot"
CONTROLS = ("whole","safe","cautious","local")
STAGES = {"base":(4,5,7,8,9,10,11), "grid":tuple(range(12,24)),
          "flat":tuple(range(24,32)), "len":tuple(range(24,32))}
PICKS = {("base",4):"plain",("base",5):"previous",
         ("flat",27):"flat100",("flat",30):"flat500",
         ("len",25):"scale3",("len",27):"scale8",("len",28):"scale16"}


def pilot_code(stage,mode,cap):
    return PICKS.get((stage,mode)) if cap==LIMIT else None


def pilot_records(view):
    require(view in ("original","compressed"),"pilot view")
    path = PILOT_DIR/"pilot.csv.gz"
    receipt = json.loads((PILOT_DIR/"manifest.json").read_bytes())
    blob = path.read_bytes()
    require(sha256(blob).hexdigest()==receipt["sha256"],"pilot data mismatch")
    count = 0
    with gzip.open(io.BytesIO(blob),"rt",encoding="ascii") as f:
        for row in csv.DictReader(f):
            count += 1
            if row.pop("view")!=view:
                continue
            stage = row.pop("set")
            r = {k:int(v) for k,v in row.items()}
            require(stage in STAGES and r["mode"] in STAGES[stage] and
                    (r["cap"]==LIMIT or (stage=="base" and r["cap"] in (128,4096)))
                    and r["t"] in PILOT and r["s"]!=r["t"]
                    and 0<r["opt"]<=r["cost"] and 0<=r["hits"]<=r["queries"]
                    and 0<=r["visits"]<=r["queries"],"bad pilot row")
            yield stage,r
    require(count==receipt["rows"]==58800,"pilot size")


def selected_pilot(view):
    chosen = {}
    for stage,r in pilot_records(view):
        name = pilot_code(stage,r["mode"],r["cap"])
        if name:
            k = r["s"],r["t"],name
            require(k not in chosen,"duplicate pilot trip")
            chosen[k] = tuple(r[f] for f in ("opt","cost","steps","queries","hits","visits"))
    require(len(chosen)==600*len(PRICES),"pilot selection size")
    return chosen


def reductions(view):
    groups = defaultdict(list)
    for stage,r in pilot_records(view):
        groups[stage,r["mode"],r["cap"]].append(r)
    require(len(groups)==49,"pilot rule count")
    output = []
    shared = None
    for (stage,mode,cap),g in sorted(groups.items()):
        pairs = {(r["s"],r["t"]):r["opt"] for r in g}
        if shared is None:
            shared = pairs
        require(len(pairs)==len(g)==600 and shared==pairs,"pilot pairs or optima")
        q = [r["queries"] for r in g]
        d = [r["cost"]/r["opt"] for r in g]
        output.append(dict(view=view,stage=stage,code=mode,limit=cap,
                           pick=pilot_code(stage,mode,cap),pairs=len(g),
                           checks=fmean(q),median=median(q),p95=nearest(q,95),maximum=max(q),
                           zero=q.count(0),ratio=fmean(d),ratio_p95=nearest(d,95),worst=max(d),
                           visits=fmean(r["visits"] for r in g),hits=sum(r["hits"] for r in g),
                           fallbacks=sum(r["misses"] for r in g)))
    return output


def audit_pilot(group,expected):
    remaining = expected.copy()
    for r in group:
        for name in PRICES:
            x = r[name]
            actual = r["opt"],x["cost"],x["moves"],x["queries"],x["hits"],x["query_visits"]
            k = r["s"],r["t"],name
            require(remaining.pop(k,None)==actual,f"pilot mismatch {k}")
    require(not remaining,"incomplete replay of pilot")
    return len(expected)


def pair_delta(rows,first,second):
    q = [r[first]["queries"]-r[second]["queries"] for r in rows]
    d = [(r[first]["cost"]-r[second]["cost"],r["opt"]) for r in rows
         if r[first]["cost"] is not None and r[second]["cost"] is not None]
    return dict(fewer=sum(x<0 for x in q),more=sum(x>0 for x in q),same=q.count(0),
                mean_checks=fmean(q),common=len(d),shorter=sum(x<0 for x,_ in d),
                longer=sum(x>0 for x,_ in d),equal=sum(x==0 for x,_ in d),
                mean_ratio=fmean(x/y for x,y in d) if d else None)


def rows_for_group(rows):
    opt = [r["opt"] for r in rows]
    baseline = [r["baseline"] for r in rows]
    arms = {}
    for name in PRICES+CONTROLS:
        a = indicators([r[name] for r in rows],opt,baseline)
        done = [r for r in rows if r[name]["cost"] is not None]
        if done:
            worst = max(done,key=lambda r:(r[name]["cost"]/r["opt"],-r["s"],-r["t"]))
            a["worst"] = dict(s=worst["s"],t=worst["t"],opt=worst["opt"],
                               cost=worst[name]["cost"],queries=worst[name]["queries"])
        delta = pair_delta(rows,name,"whole")
        a.update(found=sum(r[name]["found"] for r in rows),
                 pair_found=sum(r[name]["found"]>0 for r in rows),
                 query_visits_mean=fmean(r[name]["query_visits"] for r in rows),
                 query_visits_p95=nearest([r[name]["query_visits"] for r in rows],95),
                 checks_over_100=sum(r[name]["queries"]>100 for r in rows),
                 over_double=sum(r[name]["cost"]>2*r["opt"] for r in done),
                 more_checks=delta["more"],same_checks=delta["same"],fewer_checks=delta["fewer"])
        arms[name] = a
    pairs = {f"{a}-{b}":pair_delta(rows,a,b) for a,b in
             (("plain","safe"),("previous","cautious"),("scale3","whole"),
              ("scale3","plain"),("scale3","local"),("scale8","scale3"),("scale16","scale8"))}
    return dict(pairs=len(rows),arms=arms,paired=pairs)


def join(replay,prior,sites,cases):
    """Enforce a single complete pair universe and independent prior values."""
    pairs_ok(replay,sites,cases)
    pairs_ok(prior,sites,cases)
    ref = {key(r):r for r in prior}
    for r in replay:
        old = ref.pop(key(r))
        validate_runs(r,old,sites[r["t"]])
        for name in CONTROLS:
            r[name] = old[name]
    require(not ref,"incomplete control join")


def match_candidates(rows,candidates):
    remaining = {key(r):r for r in rows}
    require(len(remaining)==len(rows),"duplicate replay row")
    for r in candidates:
        # Numeric equality alone can silently identify 1, True and 1.0.
        replay = remaining.pop(key(r),None)
        require(json.dumps(replay,sort_keys=True)==json.dumps(r,sort_keys=True),
                "Python and C++ disagree")
    require(not remaining,"missing Python row")


def from_view(raw,runner=None):
    source,_,prior,meta = controls(raw)
    view = meta["view"]
    folder = LOCAL/("fewer-"+view)
    expected = dict(**meta,python=None,python_manifest=None)
    if not raw:
        expected["python"] = digest(PYTHON)
        expected["python_manifest"] = check_manifest(PYMETA,dict(**meta,results=expected["python"]))
        expected["physical_calls"] = meta["logical_runs"]
    receipt,binary = replay_manifest(folder,meta["sites"],expected,runner)
    data = []
    for t in meta["sites"]:
        rows = list(records(folder/f"{t}.jsonl.gz"))
        require(all(r["t"]==t for r in rows),"wrong destination archive")
        data.extend(rows)
    if not raw:
        match_candidates(data,records(PYTHON))
    prior_rows = [{k:r[k] for k in ("s","t","case","opt","baseline")+CONTROLS}
                  for r in records(prior)]
    join(data,prior_rows,source["sites"],source["cases"])
    del prior_rows
    require(replay_manifest(folder,meta["sites"],expected,binary)[0]==receipt,"changed results")
    require(controls(raw)[3]==meta,"changed controls")
    if not raw:
        require(digest(PYTHON)==expected["python"] and
                digest(PYMETA)==expected["python_manifest"],"changed candidate")
    groups = defaultdict(list)
    for r in data:
        groups[r["case"]].append(r)
    result = {}
    for case,all_rows in sorted(groups.items()):
        train = [r for r in all_rows if r["t"] in PILOT]
        test = [r for r in all_rows if r["t"] not in PILOT]
        require(len(train)==600 and len(test)==3060,"wrong split")
        if case=="pool50":
            matched = audit_pilot(train,selected_pilot(view))
        result[case] = {name:rows_for_group(group) for name,group in
                        (("all",all_rows),("pilot",train),("evaluation",test))}
    return dict(pilot_checks=matched,manifest=receipt,runner=binary,cases=result)


def pilot_table():
    combined = reductions("original")+reductions("compressed")
    with (PILOT_DIR/"summary.csv").open("w",newline="") as f:
        w = csv.DictWriter(f,fieldnames=list(combined[0]),lineterminator="\n")
        w.writeheader()
        w.writerows(combined)


def main():
    pilot_table()
    first = from_view(True)
    second = from_view(False,first["runner"])
    for view,report in (("original",first),("compressed",second)):
        print(view,report["pilot_checks"],report["runner"])
        data = report["cases"]["pool50"]["evaluation"]["arms"]
        for name in CONTROLS+PRICES:
            a = data[name]
            print(name,a["stranded"],a["queries_mean"],a["queries_p95"],a["mean"],a["max"])
        filename = ROOT/"results"/("fewer-"+view+".json")
        filename.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")


if __name__=="__main__":
    main()
