"""Verify the original-segment replacement profile without reading saved plans."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import time

from .run import LOCAL, export_map, require, sites_and_hashes


def run(folder, jobs, explicit):
    start = time.monotonic()
    sites, hashes = sites_and_hashes("original")
    graph = folder / "profile-map.txt"
    vertices = folder / "profile-vertices.txt"
    chains = export_map("original", sites, graph, vertices)
    require(sha256(vertices.read_bytes()).hexdigest() == chains["vertices_sha256"],
            "wrong raw vertices")
    exported = sha256(graph.read_bytes()).hexdigest()
    raw_edges = chains["raw_edges"]

    def verify(key):
        cmd = [folder / "profile", graph, LOCAL / "raw.txt", vertices, str(key)]
        if explicit:
            cmd.append("--explicit")
        out = subprocess.run(cmd, capture_output=True, text=True)
        require(out.returncode == 0, f"target {key} failed: {out.stderr}")
        info = json.loads(out.stdout)
        require(info["target"] == key and info["pairs"] == 60 and
                info["clear_suffixes"] == chains["vertices"] and
                info["on_path"] + info["off_path"] == 60 * raw_edges,
                f"incomplete original profile for {key}")
        return info

    found = {}
    with (folder / "profiles.jsonl").open("w") as log, ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = [pool.submit(verify, key) for key in sites]
        for future in as_completed(tasks):
            result = future.result()
            key = result["target"]
            found[key] = result
            print(json.dumps(result), file=log, flush=True)
            print(len(found), key, "sources_ms", result["sources_ms"], "tails_ms",
                  result["tails_ms"], "elapsed", round(time.monotonic()-start, 2), flush=True)
    require(found.keys() == sites.keys() and sites_and_hashes("original") == (sites, hashes)
            and sha256(graph.read_bytes()).hexdigest() == exported,
            "incomplete panel or changed profile inputs")
    require(len({r["directed_tails"] for r in found.values()}) == 1, "different tail sets")
    totals = {k: sum(v[k] for v in found.values()) for k in found[next(iter(sites))]
              if k not in {"target", "sources_ms", "tails_ms"}}
    summary = dict(maps=hashes, chains=chains, exported_sha256=exported, jobs=jobs, explicit=explicit,
                   targets=found, totals=totals, seconds=round(time.monotonic()-start, 3))
    (folder / "profiles-audit.json").write_text(json.dumps(summary, indent=2, sort_keys=True)+"\n")
    print(json.dumps(totals), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folder", type=Path)
    cli.add_argument("--jobs", type=int, default=1, choices=range(1, 5))
    cli.add_argument("--explicit", action="store_true", help="search even degree-two equivalents")
    args = cli.parse_args()
    run(args.folder.resolve(), args.jobs, args.explicit)
