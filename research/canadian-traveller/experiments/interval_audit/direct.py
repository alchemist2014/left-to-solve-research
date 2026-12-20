"""Check selected actual witnesses by deleting uncontracted segment IDs."""
import argparse
from bisect import bisect_right
from collections import Counter, defaultdict
from hashlib import sha256
import io
from itertools import accumulate
import json
from pathlib import Path
import subprocess

from .run import ARCHIVE, LOCAL, digest, inputs, load, prepare, require

# Reuse selected cases of the preceding single-segment study. These exercise
# opposite travel directions, mixed permissions and high minimum prices.
SAMPLE = ((5256,7644), (7644,5256), (3594,3837), (3837,3594), (5627,7644),
          (4399,5627), (54385,24136), (51501,5627), (3594,24136), (51501,50955))


def groups(suffix, cap, counts):
    ends = list(accumulate((w for _,w in suffix), initial=0))
    i = 0
    while i < len(suffix):
        stop = (max(i+1, bisect_right(ends, ends[i]+cap)-1) if cap else len(suffix))
        size = ends[stop]-ends[i]
        if cap:
            counts["exact_caps"] += size == cap
            counts["overlong"] += size > cap
            require(size <= cap or stop == i+1, "oversized report")
        yield ",".join(str(j) for j,_ in suffix[i:stop])
        i = stop


def verify(binary, work, raw, rows):
    by_trip = defaultdict(list)
    for row in rows:
        by_trip[row["s"],row["t"]].append(row)
    request = io.StringIO()
    print(len(by_trip), file=request)
    paths = {}
    for pair, samples in by_trip.items():
        choices = sorted({tuple(p["path"]) for row in samples for p in row["plans"]})
        print(*pair,len(choices),file=request)
        for path in choices:
            print(len(path),*path,file=request)
        paths[pair] = choices
    result = subprocess.run([binary,work/"map.txt",raw], text=True, input=request.getvalue(),
                            capture_output=True)
    require(result.returncode == 0, f"direct deletion failed: {result.stderr}")
    details, totals = [], Counter()
    for (pair, samples), line in zip(by_trip.items(), result.stdout.splitlines(), strict=True):
        info = load(line)
        require((info["s"],info["t"]) == pair, "different raw trip")
        decoded = dict(zip(paths[pair],info["paths"],strict=True))
        counts = Counter(pairs=1, paths=len(decoded), rows=len(samples),
                         searches=info["searches"], distinct_ids=info["distinct_ids"])
        for detail in decoded.values():
            counts.update({k:detail[k] for k in ("traversals","mixed_losses","deadline_equal")})
        for row in samples:
            require(row["opt"] == info["opt"], "wrong clear optimum")
            for plan in row["plans"]:
                item = decoded[tuple(plan["path"])]
                require(item["mandatory"] == row["mandatory"] and item["length"] == plan["length"],
                        "wrong raw path length or mandatory count")
                checks = [g for suffix in item["late"] for g in groups(suffix,row["cap"],counts)]
                token = sha256(" ".join(checks).encode("ascii")).hexdigest()
                require(plan["digest"] == token and plan["checks"] == len(checks),
                        "direct reports differ")
                counts.update(plans=1, checks=len(checks))
        totals.update(counts)
        details.append(dict(s=pair[0],t=pair[1],**counts))
    return dict(totals=totals,trips=details)


def sample(work):
    sites, metadata = inputs()
    main = work/"interval-audit.json"
    audit = load(main.read_bytes())
    binary = work/"direct"
    paths = [main,binary,work/"map.txt",LOCAL/"raw.txt",ARCHIVE/"manifest.json"]
    frozen = [digest(p) for p in paths]
    require(audit["study"] == metadata["study"] and audit["maps"] == metadata["info"]["maps"]
            and frozen[2:] == [audit["exported"],audit["maps"]["raw.txt"],audit["manifest"]],
            "different inputs from main audit")
    rows,files = [],{}
    for t in sorted({t for _,t in SAMPLE}):
        data = (ARCHIVE/f"{t}.jsonl.gz").read_bytes()
        files[str(t)] = sha256(data).hexdigest()
        require(files[str(t)] == audit["targets"][str(t)]["digest"], "changed target")
        rows.extend(r for r in prepare(data,sites,t) if (r["s"],t) in SAMPLE)
    require(len(rows)==4*len(SAMPLE), "incomplete direct sample")
    output = verify(binary, work, LOCAL/"raw.txt", rows)
    require([digest(p) for p in paths] == frozen and inputs() == (sites,metadata),
            "changed input files")
    output.update(audit=frozen[0], runner=frozen[1], targets=files)
    (work/"direct-sample.json").write_text(json.dumps(output,sort_keys=True,indent=2)+"\n")
    print(output["totals"],flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work",type=Path)
    sample(parser.parse_args().work.resolve())
