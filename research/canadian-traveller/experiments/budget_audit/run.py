"""Replay every stored path against an independent C++ replacement index."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import subprocess

from ..budgets import folder, inputs, validate
from ..deadline_audit.run import export_map, sites_and_hashes, unique_fields
from ..deadlines_report import _read
from ..raw import digest
from ..summarize import require


def payload(rows):
    out = StringIO()
    checks,plans = 0,0
    for row in rows:
        validate(row)
        print(row["s"],row["t"],row["opt"],row["mandatory"],len(row["plans"]),file=out)
        for p in row["plans"]:
            print(p["checks"],p["length"],p["digest"],len(p["path"]),*p["path"],file=out)
            checks += p["checks"]
            plans += 1
    return out.getvalue(),(len(rows),plans,checks)


def run(work,raw,jobs):
    binary = work/"verify"
    head = digest(binary)
    _,meta = inputs(raw)
    view = meta["info"]["view"]
    sites,hashes = sites_and_hashes(view)
    require(hashes==meta["info"]["maps"],"wrong map bytes")
    source = folder(raw)
    manifest = source/"manifest.json"
    blob = manifest.read_bytes()
    doc = sha256(blob).hexdigest()
    archive = json.loads(blob,object_pairs_hook=unique_fields)
    targets = archive.pop("targets")
    require(archive==meta and set(targets)==set(map(str,sites)),"wrong budget inputs")
    road = work/f"budget-{view}.txt"
    export_map(view,sites,road)
    h = digest(road)

    def replay(t):
        item = targets[str(t)]
        data,totals = payload(_read(source/f"{t}.jsonl.gz",item["digest"]))
        result = subprocess.run([binary,road,str(t)],text=True,input=data,
                                capture_output=True)
        require(result.returncode==0,f"replay failed at {t}, {result.stderr}")
        require(tuple(map(int,result.stdout.split()))==totals and
                totals[1]==item["plans"],"bad totals")
        return totals
    with ThreadPoolExecutor(jobs) as pool:
        totals = list(pool.map(replay,sorted(sites)))
    require(doc==digest(manifest) and head==digest(binary) and h==digest(road)
            and inputs(raw)[1]==meta,"changed inputs or binary")
    n,plans,checks = map(sum,zip(*totals))
    info = dict(view=view,manifest=doc,runner=head,exported=h,
                pairs=n,plans=plans,checks=checks)
    (source/"witnesses.json").write_text(json.dumps(info,indent=2,sort_keys=True)+"\n")
    print(view,n,plans,checks,flush=True)


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("work",type=Path,help="scratch directory containing the verify executable")
    cli.add_argument("--jobs",type=int,choices=range(1,9),default=1)
    args = cli.parse_args()
    for original in (False,True):
        run(args.work.resolve(),original,args.jobs)
