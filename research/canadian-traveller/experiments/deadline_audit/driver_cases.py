"""Small positive and negative tests of the binary archive interface."""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from .run import RATIOS, require, row_text, unique_fields


def fixture():
    # Sixty sources with one target. Source zero has a tie between
    # an irreversible two-segment chain and one direct parallel link.
    graph = ["61 61 61 62 62"] + [f"{i} {i} {i}" for i in range(61)]
    graph += ["0 60 2 2 1 0 0 1 0", "0 60 2 1 1 0 2 0"]
    graph += [f"{i} 60 2 1 1 0 {i+2} 0" for i in range(1, 60)]
    empty = sha256(b"").hexdigest()
    one = sha256(b"1").hexdigest()
    rows = []
    for i in range(60):
        base = {"checks": int(i == 0), "length": 2, "path": [i+1 if i else 0],
                "digest": one if i == 0 else empty}
        best = {"checks": 0, "length": 2, "path": [i+1], "digest": empty}
        rows.append({"s": i, "t": 60, "opt": 2, "mandatory": int(i != 0),
                     "base": {k: base.copy() for k in RATIOS},
                     "best": {k: best.copy() for k in RATIOS}})
    return graph, rows


def run(folder):
    graph, rows = fixture()
    remainder = "".join(row_text(r) for r in rows[1:])
    with TemporaryDirectory(dir=folder) as scratch:
        path = Path(scratch) / "map.txt"

        def execute(first, expected, tail=remainder, data=graph, cross=False):
            path.write_text("\n".join(data) + "\n")
            cmd = [folder / "check", path, "60"]
            if cross:
                cmd.append("--cross")
            result = subprocess.run(cmd, text=True,
                                    input=row_text(first)+tail, capture_output=True)
            if expected:
                require(result.returncode != 0 and expected in result.stderr,
                        f"missing diagnostic {expected!r}, got {result.stderr!r}")
                return
            require(result.returncode == 0, result.stderr)
            summary, *trace = result.stdout.splitlines()
            stats = json.loads(summary)
            require(stats["pairs"] == 60 and stats["mandatory"] == 59, "wrong counts")
            require(all(x["base"] == 1 and x["best"] == 0 and x["length"] == 120
                        for x in stats["ratios"].values()), "wrong totals")
            require(trace == ["0,60,1,2"] + [f"{i},60,0,2" for i in range(60)],
                    "wrong equal-time frontier")

        execute(rows[0], None)
        execute(rows[0], None, cross=True)
        for key, value, why in (
                ("length", 3, "wrong clear length"),
                ("checks", 2, "wrong query count"),
                ("path", [60], "not a permitted departure"),
                ("digest", "0"*64, "wrong ordered query IDs")):
            r = deepcopy(rows[0])
            r["best"]["1"][key] = value
            execute(r, why)
        r = deepcopy(rows[0])
        r["best"] = r["base"]
        execute(r, "wrong optimum or length tiebreak")
        execute(dict(rows[0], mandatory=1), "wrong mandatory")
        execute(dict(rows[0], opt=4), "wrong clear optimum")
        execute(rows[0], "extra or invalid input", tail=remainder+"0\n")
        execute(rows[0], "bad trip", tail="")
        execute(rows[0], "unexpected source", tail=row_text(rows[0])+remainder)
        corrupt = graph.copy()
        corrupt[-1] = "59 60 2 1 1 0 2 0"
        execute(rows[0], "repeated raw ID", data=corrupt)
        corrupt = graph.copy()
        corrupt[-1] = "59 60 2 1 1 0 61 1"
        execute(rows[0], "bad reversal offsets", data=corrupt)

    invalid = deepcopy(rows[0])
    invalid["best"]["1"]["path"] = [True]
    for action in (lambda: row_text(invalid), lambda: row_text(dict(rows[0], opt=2.0)),
                   lambda: unique_fields([("x", 1), ("x", 2)])):
        try:
            action()
        except ValueError:
            continue
        raise AssertionError("malformed JSON accepted")
    print("Passed the synthetic 60-pair archive and 15 corruption checks.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folder", type=Path)
    run(cli.parse_args().folder.resolve())
