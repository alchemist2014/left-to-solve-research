"""Reproduce and certify the predeparture classification study.

Run from the project root with --cache pointing to the replacement index
directory. Use --map for the corresponding original-chain export and --out
for a fresh directory. Outputs require no numeric optimization software.
"""

import argparse
from collections import Counter
import csv
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from experiments.shared_audit.reference import ROOT, CACHE, inputs, snapshot, require
from experiments.shared_audit.verify import validate_index
from experiments.shared_audit.recount import verify_cover
from experiments.access_audit import games, limits, rounds
from . import adaptive, batches, model, panel

RULES = {"individual": 0, "100m": 10000, "250m": 25000, "500m": 50000, "full": -1}
HERE = Path(__file__).resolve().parent
AUDIT = HERE.parent / "access_audit"


def matching(primary, audit, singles, sites, count):
    require(primary == audit, "cut enumerators disagree")
    actual = panel.decode(count, sites, primary.decode("ascii"))
    require(actual[0] == singles, "single cuts differ from replacement index")
    return actual


def _check_marks(roads, sites, one, two, local, expected):
    """Directly union the nonfree positions over pivotal worlds per trip."""
    possible = {}
    trips = panel.pairs(sites)
    for labels, indices in [(one, lambda e: (e,)), (two, lambda pair: pair)]:
        for item, mask in labels.items():
            for i, (s, _) in enumerate(trips):
                if mask & (1 << i):
                    for e in indices(item):
                        u, v, steps = roads[e]
                        for j in range(len(steps)):
                            if local and (
                                (j == 0 and u == sites[s])
                                or (j + 1 == len(steps) and v == sites[s])
                            ):
                                continue
                            possible.setdefault(e, set()).add(j)
    require(possible == expected, "endpoint observations changed")


def _loss_summary(one, two, data):
    return dict(
        trips=len(data),
        singleton_chains=len(one),
        chain_pairs=len(two),
        all_single_survivors=sum(x[2] == 0 for x in data),
        all_double_survivors=sum(x[2] + x[4] == 0 for x in data),
        single_incidences=sum(x[2] for x in data),
        single_positions=sum(x[3] for x in data),
        double_incidences=sum(x[4] for x in data),
        double_positions=sum(x[5] for x in data),
        without_single_but_with_double=sum(x[2] == 0 and x[4] > 0 for x in data),
        without_double_but_with_single=sum(x[2] > 0 and x[4] == 0 for x in data),
    )


def _policy(weights, one, two):
    best, order = adaptive.solve(weights, one, two)
    independent = limits.verify(weights, one, two, order, best)
    after = adaptive.followups(weights, one, two)
    require(after == limits.react(weights, one, two), "wrong second-closure interpretation")
    record = []
    for r in range(1, 5):
        value, steps = batches.plan(weights, one, two, r)
        require(value == batches.score(weights, one, two, steps), "open projection gap")
        certificate = rounds.verify(weights, one, two, steps, value)
        record.append(dict(**certificate, groups=steps))
    values = [x["checked"] for x in record]
    require(
        values == sorted(values, reverse=True) and values[-1] == best,
        "round sequence did not reach verified optimum",
    )
    return dict(
        rounds=record,
        sequential=dict(**independent, order=order),
        first_matching=values.index(best) + 1,
    )


def analysis(roads, sites, singles, doubles):
    data = panel.rows(roads, sites, singles, doubles)
    archive = dict(loss_summary=_loss_summary(singles, doubles, data), strategies={})
    notes = {}
    for k, labels in ((1, {}), (2, doubles)):
        notes[k] = {}
        for local in (False, True):
            needed = model.marks(roads, sites, singles, labels, local=local)
            _check_marks(roads, sites, singles, labels, local, needed)
            name = "origin" if local else "central"
            notes[k][name] = (
                needed,
                dict(chains=len(needed), positions=sum(map(len, needed.values()))),
            )

    for name, cap in RULES.items():
        fixed = {}
        for k in notes:
            for view, (needed, size) in notes[k].items():
                plan = model.reports(roads, needed, cap)
                verify_cover(roads, needed, plan, cap)
                fixed[f"{view}{k}"] = dict(**size, cost=len(plan), intervals=plan)
        weights = Counter(e for e, _, _ in fixed["central2"]["intervals"])
        result = _policy(weights, singles, doubles)
        require(result["rounds"][0]["checked"] == fixed["central2"]["cost"], "fixed cost mismatch")
        archive["strategies"][name] = dict(fixed=fixed, **result)
    return archive


def _check_export(source, text, roads):
    """Reconstruct masks independently from the presence of departure offsets."""
    with source.open(encoding="ascii") as stream:
        n, m, r, v, b = map(int, next(stream).split())
        require((v, b) == (984579, 1019101), "unexpected raw map")
        compact = iter(text.splitlines())
        require(next(compact) == f"{n} {m} {r}", "chain shape changed")
        for _ in range(r):
            s, u, _ = map(int, next(stream).split())
            require(next(compact) == f"{s} {u}", "changed terminal")
        for e in range(m):
            u, v, w, k, f, rev, *seq = map(int, next(stream).split())
            mask = int(f > 0) + 2 * int(rev > 0)
            require(next(compact) == f"{u} {v} {mask}", "changed orientation")
            steps = roads[e][2]
            require(
                len(seq) == k + f + rev
                and [p[0] for p in steps] == seq[:k]
                and sum(p[1] for p in steps) == w,
                "position disagreement",
            )
        require(not stream.read().strip(), "trailing exported chains")


def _solve(folder, data, exe):
    subprocess.run(
        [
            "g++",
            "-std=c++17",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Wpedantic",
            "-DNDEBUG",
            folder / "cuts.cpp",
            "-o",
            exe,
        ],
        check=True,
    )
    return subprocess.run([exe], input=data, stdout=subprocess.PIPE, check=True).stdout


def _digests():
    files = [
        HERE / n
        for n in (
            "cuts.cpp",
            "cuts_io.hpp",
            "panel.py",
            "model.py",
            "adaptive.py",
            "batches.py",
            "report.py",
        )
    ]
    files.extend(AUDIT / n for n in ("cuts.cpp", "limits.py", "rounds.py", "games.py"))
    files.extend(
        HERE.parent / n
        for n in (
            "ACCESS.md",
            "ROUNDS.md",
            "advance_fast/network.hpp",
            "shared/model.py",
            "shared_audit/recount.py",
            "shared_audit/bounds.py",
            "shared_audit/verify.py",
            "shared_audit/reference.py",
        )
    )
    return {path.relative_to(ROOT).as_posix(): snapshot(path) for path in files}


def _save(path, value):
    path.write_bytes((json.dumps(value, indent=2, sort_keys=True) + "\n").encode("ascii"))


def _csv(path, header, rows):
    with path.open("x", newline="", encoding="ascii") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(header.split())
        w.writerows(rows)


def replay(cache, source, out):
    require(not out.exists() or not any(out.iterdir()), "use an empty output directory")
    out.mkdir(parents=True, exist_ok=True)
    digests = _digests()
    n, roads, sites, one = panel.load(cache / "index.txt", source)
    text = panel.encode(n, roads, sites, one)
    _check_export(source, text, roads)
    compact = text.encode("ascii")
    with TemporaryDirectory() as folder:
        native = _solve(HERE, compact, Path(folder) / "native")
        alt = _solve(AUDIT, compact, Path(folder) / "alternative")
    a, b = matching(native, alt, one, sites, len(roads))
    result = analysis(roads, sites, a, b)
    examples = games.run()
    require(_digests() == digests, "programs changed during checks")
    verified = validate_index(cache, inputs(source))
    (out / "losses.txt").write_bytes(native)
    _csv(
        out / "trips.csv",
        "source target single_chains single_segments minimal_chain_pairs minimal_segment_pairs",
        panel.rows(roads, sites, a, b),
    )
    _csv(
        out / "reports.csv",
        "rule model chain start count",
        (
            (name, view, *row)
            for name, p in result["strategies"].items()
            for view, q in p["fixed"].items()
            for row in q["intervals"]
        ),
    )
    _save(out / "questions.json", result["strategies"])
    _save(out / "games.json", examples)
    costs = {
        name: dict(
            fixed={k: q["cost"] for k, q in p["fixed"].items()},
            rounds=[z["checked"] for z in p["rounds"]],
            unrestricted=p["sequential"]["worst"],
            first_matching=p["first_matching"],
        )
        for name, p in result["strategies"].items()
    }
    summary = dict(
        cuts=result["loss_summary"],
        costs=costs,
        sources=digests,
        index=verified["index"],
        exported=verified["exported"],
        compact=sha256(compact).hexdigest(),
        outputs={p.name: snapshot(p) for p in out.iterdir()},
    )
    _save(out / "summary.json", summary)
    return costs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, default=CACHE)
    parser.add_argument("--map", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(replay(args.cache, args.map, args.out), sort_keys=True))


if __name__ == "__main__":
    main()
