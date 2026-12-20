"""Independently optimize and replay the archived interval-report study."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import gzip
from hashlib import sha256
import io
import json
from pathlib import Path
import re
import subprocess
import time

from ..deadline_audit.run import (LOCAL, ROOT, RATIOS, export_map, require,
                                  sites_and_hashes, unique_fields)

CAPS = (10000, 25000, 50000, None)
EXTRA = 20
ARCHIVE = LOCAL / "intervals"
HEADER = ("s", "t", "opt", "mandatory", "surcharge", "base", "floor", "labels")
META = ("s", "t", "cap", "opt", "mandatory", "surcharge", "base", "floor")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def load(data):
    return json.loads(data, object_pairs_hook=unique_fields)


def inputs():
    sites, hashes = sites_and_hashes("original")
    info = dict(view="original", maps=hashes, sites=sorted(sites), ratios=list(RATIOS),
                protocol=digest(ROOT / "DEADLINES.md"))
    return sites, dict(info=info, study=digest(ROOT / "INTERVALS.md"),
                       ratio=2, extra=EXTRA, caps=list(CAPS))


def validate_manifest(manifest, expected, targets):
    wanted = {key: dict(digest=t["digest"], labels=t["labels"], plans=t["plans"],
                        reports=t["checks"]) for key, t in targets.items()}
    # JSON distinguishes integer fields from booleans and decimal numbers.
    require(json.dumps(manifest, sort_keys=True) ==
            json.dumps(dict(expected, targets=wanted), sort_keys=True),
            "manifest metadata, files or totals differ")


def prepare(data, sites, t):
    by_key = {}
    with gzip.open(io.BytesIO(data)) as stream:
        for line in stream:
            row = load(line)
            require(type(row) is dict and set(row) == set(HEADER) | {"cap", "plans"} and
                    all(type(row[k]) is int and row[k] >= 0 for k in HEADER) and
                    row["labels"] > 0 and row["opt"] > 0, "invalid row")
            s, cap, plans = row["s"], row["cap"], row["plans"]
            require(s in sites and s != t and row["t"] == t and
                    (cap is None or type(cap) is int and cap in CAPS) and
                    (s,cap) not in by_key, "duplicate or unexpected trip or range")
            require(type(plans) is list and 1 <= len(plans) <= EXTRA + 1, "invalid plan count")
            prior, length = -1, 2 * row["opt"] + 1
            for p in plans:
                require(type(p) is dict and set(p) == {"checks", "length", "digest", "path"},
                        "invalid plan fields")
                q, w, path = p["checks"], p["length"], p["path"]
                require(type(q) is int and prior < q <= plans[0]["checks"] + EXTRA and
                        type(w) is int and row["opt"] <= w < length and type(path) is list and
                        path and all(type(e) is int and e >= 0 for e in path) and
                        type(p["digest"]) is str and re.fullmatch("[0-9a-f]{64}", p["digest"]),
                        "invalid frontier or plan")
                prior, length = q, w
            by_key[s,cap] = row
    order = [(s,c) for s in sorted(sites) if s != t for c in CAPS]
    require(t in sites and len(sites) == 61 and set(by_key) == set(order), "incomplete coverage")
    return [by_key[k] for k in order]


def payload(rows):
    out = io.StringIO()
    for row in rows:
        print(row["s"], row["t"], row["cap"] or 0, row["opt"], row["mandatory"],
              row["surcharge"], row["base"], row["floor"], len(row["plans"]), file=out)
        for p in row["plans"]:
            print(p["checks"], p["length"], p["digest"], len(p["path"]), *p["path"], file=out)
    return out.getvalue().encode("ascii")


def check_target(binary, work, raw, data, sites, t):
    rows = prepare(data, sites, t)
    cmd = [binary, work/"map.txt", work/"vertices.txt", raw, str(t)]
    result = subprocess.run(cmd, input=payload(rows), capture_output=True)
    require(result.returncode == 0, f"target {t} failed: {result.stderr.decode()}")
    records = result.stdout.splitlines()
    require(len(records) == len(rows), "incomplete target output")
    lines = bytearray()
    totals = {"full" if c is None else str(c): Counter() for c in CAPS}
    for row, line in zip(rows, records, strict=True):
        value = load(line)
        scores = [[p["checks"],p["length"]] for p in row["plans"]]
        require(all(row[k] == value[k] for k in META) and scores == value["scores"],
                "different independent scores")
        require(value["steps"] == sum(len(p["path"]) for p in row["plans"]) and
                value["raw_ids"] >= sum(q for q,_ in scores), "incomplete witness replay")
        key = "full" if row["cap"] is None else str(row["cap"])
        totals[key].update(rows=1, plans=len(scores), checks=sum(q for q,_ in scores),
                           minimum=scores[0][0], length=scores[0][1], floor=value["floor"],
                           base=value["base"], surcharge=value["surcharge"], labels=row["labels"],
                           search_labels=value["search_labels"], passes=value["passes"],
                           raw_ids=value["raw_ids"], steps=value["steps"])
        saved = {k:value[k] for k in (*META, "scores")}
        lines.extend((json.dumps(saved, separators=(",",":"))+"\n").encode("ascii"))
    fields = {k:sum(c[k] for c in totals.values()) for k in totals["full"]}
    info = dict(target=t, pairs=60, digest=sha256(data).hexdigest(), variants=totals,
                scores=sha256(lines).hexdigest(), **fields)
    return info, bytes(lines)


def run(work, jobs, wait):
    start = time.monotonic()
    deadline = start + wait
    work.mkdir(exist_ok=True, parents=True)
    binary = work/"verify"
    runner = digest(binary)
    sites, meta = inputs()
    road, mapping = work/"map.txt", work/"vertices.txt"
    chains = export_map("original", sites, road, mapping)
    exported, vertices = digest(road), digest(mapping)
    require(vertices == chains["vertices_sha256"] and
            chains["raw_sha256"] == meta["info"]["maps"]["raw.txt"], "wrong exported map")

    def verify(t):
        path = ARCHIVE / f"{t}.jsonl.gz"
        while True:
            try:
                data = path.read_bytes()
                if not data:
                    raise EOFError("empty member")
                return check_target(binary, work, LOCAL/"raw.txt", data, sites, t)
            except (FileNotFoundError, EOFError, gzip.BadGzipFile):
                if time.monotonic() >= deadline:
                    raise
                time.sleep(2)

    sizes = {p.name:p.stat().st_size for p in ARCHIVE.glob("*.jsonl.gz")}
    order = sorted(sites, key=lambda t:-sizes.get(f"{t}.jsonl.gz",0))
    targets, parts = {}, {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = [pool.submit(verify,t) for t in order]
        for task in as_completed(tasks):
            info, scores = task.result()
            t = info["target"]
            targets[str(t)], parts[t] = info, scores
            print(len(parts), t, info["plans"], info["search_labels"], info["passes"],
                  round(time.monotonic()-start,2), flush=True)
    manifest = ARCHIVE/"manifest.json"
    while not manifest.exists() and time.monotonic() < deadline:
        time.sleep(2)
    blob = manifest.read_bytes()
    validate_manifest(load(blob), dict(meta,chains=chains), targets)
    require(set(parts) == set(sites) and len(targets) == 61 and
            {p.name for p in ARCHIVE.glob("*.jsonl.gz")} == {f"{t}.jsonl.gz" for t in sites},
            "incomplete panel or unexpected files")
    for key, item in targets.items():
        require(item["digest"] == digest(ARCHIVE/f"{key}.jsonl.gz"), "changed archive")
    require(blob == manifest.read_bytes() and digest(binary) == runner and
            digest(road) == exported and digest(mapping) == vertices and
            inputs() == (sites,meta), "input or executable changed")
    lines = b"".join(parts[t] for t in sorted(parts))
    variants = {k:Counter() for k in next(iter(targets.values()))["variants"]}
    for item in targets.values():
        for k,v in item["variants"].items():
            variants[k].update(v)
    totals = {k:sum(v[k] for v in variants.values()) for k in variants["full"]}
    require(totals["rows"] == 14640 and all(v["rows"] == 3660 for v in variants.values()),
            "wrong aggregate coverage")
    audit = dict(view="original", ratio=2, extra=EXTRA, caps=list(CAPS),
                 study=meta["study"], protocol=meta["info"]["protocol"],
                 maps=meta["info"]["maps"], sites=sorted(sites), chains=chains,
                 manifest=sha256(blob).hexdigest(), runner=runner, exported=exported,
                 vertices=vertices, scores=sha256(lines).hexdigest(),
                 pairs=3660, targets=targets, variants=variants, **totals)
    (work/"interval-scores.jsonl").write_bytes(lines)
    (work/"interval-audit.json").write_text(json.dumps(audit, indent=2, sort_keys=True)+"\n")
    print(json.dumps(totals),flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("work", type=Path, help="scratch directory containing the verifier")
    cli.add_argument("--jobs", type=int, choices=range(1,5), default=1)
    cli.add_argument("--wait", type=int, default=0, help="seconds to await unfinished archives")
    args = cli.parse_args()
    run(args.work.resolve(), args.jobs, args.wait)
