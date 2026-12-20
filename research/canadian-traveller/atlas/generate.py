"""Build the atlas payload from pinned local data and verified plan archives."""
import argparse
from collections import Counter
import csv
from itertools import permutations
from pathlib import Path

from experiments.deadline_audit.run import sites_and_hashes
from experiments.shared.report import read, STORE
from experiments.shared_audit.recount import _roads, _target
from experiments.shared_audit.verify import INDEX_SHA, parse, RANGES
from experiments.shared_audit.reference import CACHE, DATA, snapshot, require
from .derive import (PathBook, index_pairs, build_cover, baseline, assess,
                     summarize, labels, packed)
from .shore import geography
from .expand import extract


MAP = DATA.parent/"roads"/"local"
PINS = {
    STORE/"summary.json": "45b2397b391ce68208726ff0eb2c4f0b0970df9a0535093de4921b71169fd9b2",
    STORE/"trips.csv": "bef20f43959423bae99dbb60039dc2a283fa90efee39f4c55d33f09e602790f3",
    STORE/"reports.csv": "c1945cc7bd493ab9a39f45e8d0098e4aa919ad249eea1e49aa7e398530e3599b",
    MAP/"hospitals.tsv": "b74f110e5de58b4922fbfb618b0e6a5829abf12f942cff9425fc9c007776c386",
    STORE.parent/"intervals.csv": "d6c0ad45fe6aaaaedd38ff625043ae6fe7a3335f9e60b4228ed94e1209038a2c",
}


def separate(cases, pairs):
    best = {name: {} for name in cases if name != "none"}
    with (STORE.parent/"intervals.csv").open() as data:
        for r in csv.DictReader(data):
            rule = r["range"]
            outcomes = best["individual" if rule == "segment" else rule]
            key = int(r["s"]), int(r["t"])
            value = int(r["checks"]), int(r["clear_cm"]), int(r["opt_cm"])
            outcomes[key] = min(outcomes.get(key, value), value)
    for rule, outcomes in best.items():
        require(set(outcomes) == set(pairs), "incomplete single-trip table")
    return best


def receipts(roads, keys, doc):
    """Cross-check both interchange CSV files against the actual witness lists."""
    data, plans, lookup = {}, {}, {}
    for name, cap in RANGES.items():
        label = "none" if name == "none" else name + "-plan"
        summary = doc["panels"][label]
        raw = read(label, summary["digest"])
        data[name] = index_pairs(keys, raw["trips"], name == "none")
        lookup[name], records = build_cover(roads, raw["reports"], cap)
        require(doc["optima"].get(name, 0) == len(records) and
                len(records) == summary["counts"]["reports"], "different optimum")
        c = Counter()
        for e, start, n, w in records:
            c["positions"] += n
            c["length"] += w
            c["exceptions"] += int(cap > 0 and w > cap)
            c["whole"] += int(n == len(roads[e][2]))
        plans[name] = {"reports": records, "cap": cap, "scope": dict(c), "trips": []}
        if name != "none":
            prior = doc["previous"][name]
            plans[name]["counts"] = [prior[k] for k in ("total", "dedup", "regroup")]
    with (STORE/"reports.csv").open() as stream:
        csv_reports = list(csv.reader(stream))[1:]
    expected = [[name, *map(str, r[:3])] for name, result in plans.items()
                for r in result["reports"]]
    require(csv_reports == expected, "report order differs")
    checked = set()
    with (STORE/"trips.csv").open() as stream:
        for r in csv.DictReader(stream):
            if r["purchase"] not in ("plan", "none"):
                continue
            s, t = int(r["s"]), int(r["t"])
            k = r["rule"]
            d, w = int(r["direct_cm"]), int(r["clear_cm"])
            require(data[k][s, t][:2] == (d, w), "distance mismatch")
            checked.add((k, s, t))
    require(len(checked) == len(data)*len(keys)*(len(keys)-1), "missing CSV row")
    return data, plans, lookup


def verify_totals(doc, base, plans):
    for name, plan in plans.items():
        costs = [(b[2], t[0]) for b, t in zip(base, plan["trips"], strict=True)]
        stats = summarize(costs)
        plan["stats"] = stats
        label = "none" if name == "none" else name + "-plan"
        reference = doc["panels"][label]["metrics"]
        require(stats["served"] == reference["guaranteed"] and
                stats["shortest"] == reference["shortest"] and
                abs(stats["mean"]/100000-reference["mean_extra_km"]) < 1e-10 and
                stats["p95"]/100000 == reference["p95_extra_km"] and
                stats["max"]/100000 == reference["max_extra_km"],
                "inconsistent distribution")
        if name != "none":
            require(sum(x[4] for x in plan["trips"]) == plan["counts"][0],
                    "individual counts differ")
            used = Counter(i for t in plan["trips"] for i in t[2])
            require(set(used) == set(range(len(plan["reports"]))), "unused report")
            plan["uses"] = [used[i] for i in range(len(used))]
        print(name, stats, "checks used", sum(len(r[2]) for r in plan["trips"]), flush=True)


def analyze(f, doc):
    n, sites, roads = _roads(f)
    require(list(sites) == doc["index"]["sites"], "site order")
    pairs = list(permutations(sites, 2))
    data, plans, paid = receipts(roads, sites, doc)
    choices = separate(plans, pairs)
    book = PathBook()
    direct, loss = {}, {}
    for t, goal in sites.items():
        dist, changes = _target(f, n, sites, t)
        for s, source in sites.items():
            if s == t:
                continue
            d = dist[source][0]
            # A broken through-chain loses the trip iff every route uses
            # that chain. Count physical positions in the source graph.
            loss[s, t] = sum(len(roads[e][2]) for e, delta in changes[s].items()
                             if delta == -1)
            direct[s, t] = [s, t, d, book.add(baseline(roads, dist, source, goal))]
            for name, by_pair in data.items():
                informed, cost, path = by_pair[s, t]
                require(informed == d, "informed cost mismatch")
                if cost < 0:
                    by_pair[s, t] = [cost, -1, [], []]
                    continue
                w, used, stress = assess(roads, dist, changes[s], source, goal, path, paid[name])
                require(cost == w, "different path length")
                record = [cost, book.add(path), used, stress]
                if name != "none":
                    count, length, opt = choices[name][s, t]
                    require(opt == d and count <= len(used) and d <= length <= 2*d,
                            "separate plan inconsistent")
                    record.extend([count, length])
                by_pair[s, t] = record
    require(not f.read().strip(), "unexpected trailing index data")
    base = [direct[p] for p in pairs]
    for name, by_pair in data.items():
        plans[name]["trips"] = [by_pair[p] for p in pairs]
    verify_totals(doc, base, plans)
    result = dict(plans=plans, base=base, chunks=book.chunks, paths=book.paths,
                  disconnect=[loss[p] for p in pairs])
    return result, roads, book.used


def build(index, pbf):
    for path, pin in PINS.items():
        require(snapshot(path) == pin, f"unexpected input: {path.name}")
    doc = parse((STORE/"summary.json").read_bytes())
    require(snapshot(index) == INDEX_SHA == doc["index"]["index"], "incorrect index")
    keys, _ = sites_and_hashes("original")
    with index.open(encoding="ascii") as f:
        data, roads, used = analyze(f, doc)
    study, additional = extract(STORE.parent/"staged", data, roads)
    print("Geographic join", len(used), "+", len(additional - used), "chains", flush=True)
    data.update(geography(pbf, keys, roads, used | additional, doc))
    study["extraGeo"] = {e: data["geo"].pop(e) for e in sorted(additional - used)}
    with (MAP/"hospitals.tsv").open(encoding="utf-8") as f:
        rows = csv.DictReader(f, delimiter="\t")
        data["names"] = labels([(r["node"], r["city"]) for r in rows], keys)
    data["study"] = study
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=Path, default=CACHE/"index.txt")
    parser.add_argument("--pbf", type=Path, default=MAP/"input"/"puerto-rico-180101.osm.pbf")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    result = build(args.index, args.pbf)
    args.out.write_text(packed(result), encoding="utf-8")
    print("Payload bytes", args.out.stat().st_size)


if __name__ == "__main__":
    main()
