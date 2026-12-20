"""Check saved road witnesses with the independent C++ optimizer.

Usage and dependencies are in this directory's README. The sole imported
study routine is the original-segment map contraction. Compressed data and
archive rows are read directly from the frozen text and gzip files.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import gzip
import io
import json
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
LOCAL = ROOT / "local"
RATIOS = ("1", "1.05", "1.10", "1.25", "1.5", "2", "3", "arrival")
HASHES = {
    "raw.txt": "1e662844c85f1a592d7b4c20fb31bfa671217f1cc1de7399623a1f310cd34f78",
    "mixed.txt": "60b5a728ae8ef4e18952b215e45fc8597bf5ba1e10b8b1426169f30032500573",
    "raw.json": "c270df901f81aae772e54479aa95b29988be76adb099adefcc1bf29004a7c1e9",
}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def unique_fields(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate JSON key")
    return result


def sites_and_hashes(view):
    road = "raw.txt" if view == "original" else "mixed.txt"
    keys = {}
    for name in (road, "raw.json"):
        data = (LOCAL / name).read_bytes()
        keys[name] = sha256(data).hexdigest()
        require(keys[name] == HASHES[name], f"wrong input digest for {name}")
    raw = json.loads(data, object_pairs_hook=unique_fields)["sites"]
    sites = {int(k): v for k, v in raw.items()}
    require(len(sites) == len(set(sites.values())) == 61, "wrong sites")
    return dict(sorted(sites.items())), keys


def export_map(view, sites, path, raw_vertices=None):
    """Emit endpoints, lengths, raw IDs and offsets on permitted departures."""
    with path.open("w", encoding="ascii", newline="\n") as out:
        if view == "original":
            from ..deadline_roads import load
            roads = load(LOCAL / "raw.txt", sites)
            if raw_vertices is not None:
                raw_vertices.write_text("".join(f"{v}\n" for v in roads.vertices))
            meta = roads.describe()
            graph = roads.net.graph
            print(graph.n, len(graph.edges), len(sites),
                  meta["raw_vertices"], meta["raw_edges"], file=out)
            for key, x in sites.items():
                print(key, roads.sites[key], x, file=out)
            for e, (u, v, w) in enumerate(graph.edges):
                ids = roads.chains[e]
                forward = roads.offsets(e, u) if any(
                    a == e for _, _, a in roads.net.out[u]) else ()
                backward = roads.offsets(e, v) if any(
                    a == e for _, _, a in roads.net.out[v]) else ()
                print(u, v, w, len(ids), len(forward), len(backward),
                      *ids, *forward, *backward, file=out)
            return meta
        with (LOCAL / "mixed.txt").open() as source:
            n, m = map(int, next(source).split())
            print(n, m, len(sites), n, m, file=out)
            for key in sites:
                print(key, key, key, file=out)
            for e, line in enumerate(source):
                u, v, w, f, b = map(int, line.split())
                require(f in (0, 1) and b in (0, 1), "bad permissions")
                print(u, v, w, 1, f, b, e, *([0] * (f + b)), file=out)
    return None


def archive_bytes(view, target, expected=None):
    data = (LOCAL / f"deadlines-{view}" / f"{target}.jsonl.gz").read_bytes()
    checksum = sha256(data).hexdigest()
    if expected is not None:
        require(expected == checksum, f"wrong archive digest for {target}")
    return data, checksum


def rows(data):
    with gzip.open(io.BytesIO(data), "rb") as f:
        for line in f:
            yield json.loads(line, object_pairs_hook=unique_fields)


def row_text(row):
    """Validate serialization before handing records to the independent binary."""
    header = tuple(row[k] for k in ("s", "t", "opt", "mandatory"))
    require(all(type(v) is int for v in header), "noninteger trip metadata")
    out = io.StringIO()
    print(*header, file=out)
    for group in ("base", "best"):
        require(set(row[group]) == set(RATIOS), "wrong ratio set")
        for key in RATIOS:
            item = row[group][key]
            path = item["path"]
            require(set(item) == {"checks", "length", "path", "digest"}
                    and type(item["checks"]) is int and type(item["length"]) is int
                    and re.fullmatch("[0-9a-f]{64}", item["digest"])
                    and isinstance(path, list) and all(type(e) is int for e in path),
                    "malformed path entry")
            print(item["checks"], item["length"], item["digest"], len(path),
                  *path, file=out)
    return out.getvalue()


def check_target(view, folder, target, deadline, cross=False):
    # Optional bounded wait permits same-session verification while the
    # source process is still writing its gzip members. Every byte digest
    # is checked against the completed manifest before a full run succeeds.
    while True:
        try:
            data, checksum = archive_bytes(view, target)
            if not data:
                raise EOFError("empty gzip member")
            payload = "".join(row_text(r) for r in rows(data))
            break
        except (FileNotFoundError, EOFError, gzip.BadGzipFile):
            if time.monotonic() >= deadline:
                raise
            time.sleep(2)
    cmd = [folder / "check", folder / f"{view}.txt", str(target)]
    if cross:
        cmd.append("--cross")
    checked = subprocess.run(cmd, input=payload, text=True, capture_output=True)
    require(checked.returncode == 0, f"target {target} failed: {checked.stderr}")
    line, frontier = checked.stdout.split("\n", 1)
    stats = json.loads(line)
    require(stats["pairs"] == 60 and stats["target"] == target, "incomplete target check")
    stats["digest"] = checksum
    return stats, frontier


def run(view, folder, jobs, subset, wait=0, cross=False):
    start = time.monotonic()
    sites, hashes = sites_and_hashes(view)
    folder.mkdir(exist_ok=True, parents=True)
    map_file = folder / f"{view}.txt"
    chains = export_map(view, sites, map_file)
    source = LOCAL / f"deadlines-{view}"
    protocol = sha256((ROOT / "DEADLINES.md").read_bytes()).hexdigest()
    targets = sorted(subset or sites)
    require(set(targets) <= set(sites) and len(targets) == len(set(targets)), "bad target IDs")
    prefix = f"{view}-subset" if subset else view
    deadline = start + wait
    # Submit already-written, large archives first, independent of output order.
    sizes = {p.name: p.stat().st_size for p in source.glob("*.jsonl.gz")}
    order = sorted(targets, key=lambda t: -sizes.get(f"{t}.jsonl.gz", 0))
    found = {}
    traces = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        pending = [pool.submit(check_target, view, folder, t, deadline, cross) for t in order]
        for future in as_completed(pending):
            info, frontier = future.result()
            t = info["target"]
            found[t], traces[t] = info, frontier
            print(view, len(found), t, "index_ms", info["index_ms"],
                  "search_ms", info["search_ms"], "elapsed",
                  round(time.monotonic() - start, 2), flush=True)
    require(set(found) == set(targets) and sites_and_hashes(view) == (sites, hashes),
            "incomplete coverage or changed source")
    if not subset:
        while not (source / "manifest.json").exists() and time.monotonic() < deadline:
            time.sleep(2)
        manifest = json.loads((source / "manifest.json").read_bytes(),
                              object_pairs_hook=unique_fields)
        require(manifest["view"] == view and manifest["chains"] == chains
                and manifest["maps"] == hashes and manifest["sites"] == sorted(sites)
                and manifest["protocol"] == protocol and manifest["ratios"] == list(RATIOS)
                and set(manifest["targets"]) == set(map(str, sites)), "manifest mismatch")
        require({p.name for p in source.glob("*.jsonl.gz")} ==
                {f"{t}.jsonl.gz" for t in sites}, "missing or unexpected archive")
        for t in targets:
            expected = manifest["targets"][str(t)]["digest"]
            require(found[t]["digest"] == expected, f"checked bytes changed at target {t}")
            archive_bytes(view, t, expected)
    totals = {k: sum(item[k] for item in found.values())
              for k in ("pairs", "clear", "mandatory", "scanned", "settled")}
    totals["ratios"] = {
        k: {field: sum(item["ratios"][k][field] for item in found.values())
            for field in ("base", "best", "length", "labels")} for k in RATIOS}
    csv = "s,t,checks,length\n" + "".join(traces[t] for t in targets)
    (folder / f"{prefix}-frontier.csv").write_bytes(csv.encode("ascii"))
    summary = dict(view=view, subset=bool(subset), cross=cross, maps=hashes, chains=chains,
                   seconds=round(time.monotonic()-start, 3), jobs=jobs, protocol=protocol,
                   frontier_sha256=sha256(csv.encode("ascii")).hexdigest(),
                   exported_sha256=sha256(map_file.read_bytes()).hexdigest(),
                   totals=totals, targets=found)
    (folder / f"{prefix}-audit.json").write_text(json.dumps(summary, indent=2,
                                                            sort_keys=True) + "\n")
    print(json.dumps(totals), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path, help="scratch folder with compiled check binary")
    parser.add_argument("view", choices=("compressed", "original"))
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 5))
    parser.add_argument("--targets", type=int, nargs="+", help="partial check without manifest")
    parser.add_argument("--wait", type=int, default=0,
                        help="seconds allowed for archives still being generated")
    parser.add_argument("--cross", action="store_true",
                        help="also solve by price buckets and compare all factor-two scores")
    args = parser.parse_args()
    run(args.view, args.folder.resolve(), args.jobs, args.targets, args.wait, args.cross)
