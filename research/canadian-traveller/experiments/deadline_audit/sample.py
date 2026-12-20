"""Directly optimize and replay selected trips on the uncompressed roads."""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import subprocess
import time

from .run import LOCAL, archive_bytes, export_map, require, rows, row_text, sites_and_hashes

# Deliberate coverage sample. Two short opposing pairs, then two trips
# crossing a reversible prefix and a one-way section of the same chain.
PAIRS = ((5256, 7644), (7644, 5256), (3594, 3837), (3837, 3594),
         (5627, 7644), (4399, 5627))


# Additional targeted cases where arrival itself still costs checks.
EXTRA = ((54385, 24136), (51501, 5627))


# Chosen after the price sweep. In order, largest factor-two saving
# (one of the tied trips), largest residual cost at two, longest clear
# distance and highest arrival-only cost.
EXTREMES = ((20935, 45517), (3594, 24136), (16657, 25728), (51501, 50955))


def sample(folder, extra=False, extremes=False):
    if extremes:
        pairs, prefix = EXTREMES, "extremes"
    elif extra:
        pairs, prefix = EXTRA, "extra"
    else:
        pairs, prefix = PAIRS, "sample"
    start = time.monotonic()
    sites, hashes = sites_and_hashes("original")
    subset = []
    digests = {}
    manifest = LOCAL / "deadlines-original" / "manifest.json"
    receipts = json.loads(manifest.read_text())["targets"] if manifest.exists() else {}
    for s, t in pairs:
        expected = receipts.get(str(t), {}).get("digest")
        data, digests[t] = archive_bytes("original", t, expected)
        row, = [r for r in rows(data) if r["s"] == s and r["t"] == t]
        subset.append(row_text(row))
    # Write a separate copy, so a concurrent full audit can read its own.
    map_file = folder / f"{prefix}-map.txt"
    vertices = folder / f"{prefix}-vertices.txt"
    export_map("original", sites, map_file, vertices)
    table = folder / f"{prefix}-deletions.csv"
    payload = str(len(pairs)) + "\n" + "".join(subset)
    cmd = [folder / "raw_check", map_file, LOCAL / "raw.txt", table, vertices]
    checked = subprocess.run(cmd, input=payload, text=True, capture_output=True)
    require(checked.returncode == 0, f"raw sample failed: {checked.stderr}")
    stats = [json.loads(line) for line in checked.stdout.splitlines()]
    require(tuple((r["s"], r["t"]) for r in stats) == pairs, "wrong raw sample")
    if extra:
        require(all(r["arrival_checks"] > 0 for r in stats), "missed positive arrival costs")
    elif not extremes:
        require(sum(r["mixed_losses"] for r in stats) > 0, "missed mixed reversal losses")
    require(sites_and_hashes("original") == (sites, hashes), "raw inputs changed")
    totals = {k: sum(r[k] for r in stats) for k in stats[0] if k not in {"s", "t", "frontier"}}
    result = dict(maps=hashes, targets=digests, trips=stats, totals=totals,
                  table_sha256=sha256(table.read_bytes()).hexdigest(),
                  seconds=round(time.monotonic()-start, 3))
    (folder / f"{prefix}-audit.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--extra", action="store_true", help="two positive-cost arrival cases")
    group.add_argument("--extremes", action="store_true", help="four post hoc extreme cases")
    args = parser.parse_args()
    sample(args.folder.resolve(), args.extra, args.extremes)
