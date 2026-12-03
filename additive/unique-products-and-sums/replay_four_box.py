"""Replay the prescribed 37 disjoint ranges and compare every output byte."""
import hashlib
import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


def main():
    source_dir = Path(__file__).resolve().parent
    executable = Path(sys.argv[1]).resolve()
    mode = sys.argv[2] if len(sys.argv) == 3 else "relations"
    if mode not in {"relations", "conflicts"}:
        raise ValueError("expected relations or conflicts")
    stem = "four_box" if mode == "relations" else "four_conflicts"
    receipt = json.loads((source_dir / f"{stem}.json").read_text())
    assert hashlib.sha256((source_dir / f"{stem}.cpp").read_bytes()).hexdigest() == receipt["source_sha256"]
    bound = receipt["bound"]

    def replay(start):
        end = min(start + 19, bound)
        arguments = (bound, start, end) if mode == "relations" else (start, end, bound)
        return subprocess.check_output([executable, *map(str, arguments)])

    with ThreadPoolExecutor(max_workers=3) as workers:
        parts = list(workers.map(replay, range(1, bound + 1, 20)))
    assert len(parts) == receipt["blocks"]
    assert b"".join(parts) == (source_dir / f"{stem}.txt").read_bytes()
    print(f"Verified all {len(parts)} block outputs at bound {bound}.")


if __name__ == "__main__":
    main()
