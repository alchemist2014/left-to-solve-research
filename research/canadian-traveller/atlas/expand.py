"""Convert certified 250 m results to exact, offline comparison data."""
import csv
import gzip
from hashlib import sha256
from io import StringIO

from experiments.shared_audit.verify import INDEX_SHA, parse, require
from .derive import packed


PINS = {
    "common": "5eef29250c4da2fdb1ae305f07fe8b1c723e1d2ad4011efcc125feb24d01feea",
    "nested": "dd101227e9eba25b6ff9684cb94334140d131899e3e419321c4aeeaac0beb6c0",
    "panel": "39e3536c33358398e542dab225eaf8a7785cf6b3744cd5fddd969f0b6c6b49a0",
    "batches": "db89a931859e25f2fd8386e69ff18ba95fab584c7ef44737c905d746f396fbf0",
    "upgrades": "2e3006c24dbac3755fbbd63d7dc3ba9de2c107ad6603ca815f7b5c6f38fc39a0",
    "frontiers": "47c99e8b8c4a050ac0bbf05bb72384f00a33349e8777db6dfd36d41902502362",
}
COMPARISON = "2ccbfae7e960097760978fd352e6010e3c259ae5c30db5368796634819f7a5bc"
CAP = 25000
MAX = 2**53 - 1


def ints(row, n):
    return (type(row) in (list, tuple) and len(row) == n
            and all(type(x) is int and abs(x) <= MAX for x in row))


def intervals(widths, triples, cap_cm):
    """Preserve order and overlap, counting a physical position once per interval."""
    require(type(cap_cm) is int and cap_cm >= 0, "bad group length")
    records, seen = [], set()
    for row in triples:
        require(ints(row, 3) and tuple(row) not in seen, "invalid or duplicate interval")
        e, i, n = row
        require(0 <= e < len(widths) and 0 <= i < i+n <= len(widths[e]), "interval bounds")
        cm = widths[e][i:i+n]
        require(ints(cm, n) and min(cm) > 0 and (n == 1 or sum(cm) <= cap_cm),
                "segment length or span")
        records.append([e, i, n, sum(cm)])
        seen.add(tuple(row))
    return records


def check_prefix(full, current, count):
    require(type(count) is int and 0 <= count <= len(full)
            and packed(current) == packed(full[:count]), "not an ordered prefix")


def align(base, pairs, values):
    """Do not conflate destination-major archives with source-major display order."""
    keys = [row[:2] for row in base]
    for rows in (keys, pairs):
        require(all(ints(r, 2) and r[0] != r[1] for r in rows), "ordered pair expected")
    table = dict(zip(map(tuple, pairs), values, strict=True))
    require(len(table) == len(pairs) == len(keys) and set(map(tuple, keys)) == table.keys(),
            "missing or duplicate trip")
    return [table[tuple(k)] for k in keys]


def purchase_call(calls, rule, prefix):
    require(all(ints(r, 3) for r in prefix)
            and len(set(map(tuple, prefix))) == len(prefix), "purchases must be distinct")
    expected = packed(sorted(prefix))
    matches = [key for key, row in calls.items()
               if key.startswith(rule+"-") and packed(row["extras"]) == expected]
    require(len(matches) == 1, "missing or ambiguous replay")
    return matches[0]


def encode_priority(rows):
    """Delta-code two columns and mark changes of the exact worst-trip ratio."""
    minimum, cost, roof = [], [], []
    last, premium, limit = 0, 0, None
    for b, row in enumerate(rows):
        require(ints(row, 6), "priority row format")
        i, total, n, d, worst, extra = row
        require(i == b and total > 0 and 0 < d <= n <= 2*d
                and extra == worst-total >= 0, "priority arithmetic")
        if limit:
            require(total <= last and n*limit[1] <= d*limit[0], "priority monotonicity")
        if limit != (n, d):
            roof.append([b, n, d])
            limit = n, d
        minimum.append(total - last)
        cost.append(extra - premium)
        last, premium = total, extra
    require(minimum, "no budgets")
    return {"minimum": minimum, "premium": cost, "roof": roof}


def decode_priority(series):
    require(type(series) is dict and set(series) == {"minimum", "premium", "roof"}
            and all(type(x) is list and x for x in series.values()), "missing priority series")
    roof = series["roof"]
    require(all(ints(r, 3) for r in roof) and roof[0][0] == 0, "bad ratio data")
    points = []
    total = extra = k = 0
    for i, diffs in enumerate(zip(series["minimum"], series["premium"], strict=True)):
        require(ints(diffs, 2), "non-integer difference")
        if k + 1 < len(roof) and roof[k+1][0] == i:
            k += 1
        total += diffs[0]
        extra += diffs[1]
        points.append([i, total, *roof[k][1:], total + extra, extra])
    require(encode_priority(points) == series, "invalid priority breakpoints")
    return points


def checked(path, digest, *, unpack=False):
    raw = path.read_bytes()
    if unpack:
        raw = gzip.decompress(raw)
    require(sha256(raw).hexdigest() == digest, f"source differs: {path.name}")
    return raw


def orders(folder, common, nested, start, intern):
    def plan(kind, b):
        independent = kind == "independent"
        source = "common" if independent else "nested"
        name = ("" if independent else kind + "/") + f"upper{b}.json.gz"
        digests = (common if independent else nested)["digests"]
        raw = checked(folder / source / name, digests[name])
        record = parse(gzip.decompress(raw))
        require(record["budget"] == b and record["span"] == CAP, "wrong allowance")
        return intern(record["plan"])

    original = [intern([r[:3] for r in start])]
    original.extend(plan("independent", b) for b in range(1, 25))
    original.append([])
    counts = list(map(len, original))
    require(common["bounds"] == [[k, k] for k in counts] and nested["independent"] == counts,
            "independent bounds")
    schedules = {"independent": original}
    for name in ("additive", "ratio"):
        entries = nested[name]
        full = plan(name, 0)
        for b, k in enumerate(entries["counts"]):
            row = full if not b else ([] if b == 25 else plan(name, b))
            check_prefix(full, row, k)
        schedules[name] = {"full": full, "counts": entries["counts"],
                           "maximum_extra": entries["maximum_extra"], "factor": entries["factor"]}
    return schedules


def purchases(folder, base, original, summary, intern, paired):
    """Differences are positive integer savings relative to the previous round."""
    key = "batches" if paired else "upgrades"
    steps = summary["steps"] if paired else summary["rules"]["250m"]["steps"]
    old = original
    prefix, out = [], []
    for step in [None, *steps]:
        added = [] if not step else (step["offers"] if paired else [step["winner"]])
        prefix.extend(added)
        k = len(prefix)
        token = f"purchases-{k:02d}" if paired else purchase_call(summary["calls"], "250m", prefix)
        raw = checked(folder / key / (token+".json.gz"), summary["sha256"][token], unpack=True)
        ledger = parse(raw)
        now = align(base, [r[:2] for r in ledger], [r[2] for r in ledger])
        require(all(type(w) is int and b[2] <= w <= v
                    for b, w, v in zip(base, now, old, strict=True)), "impossible cost")
        changes = [[i, v-w] for i, (v, w) in enumerate(zip(old, now, strict=True)) if v != w]
        require((len(changes), sum(old)-sum(now)) ==
                ((step["hits"], step["saved"]) if step else (0, 0)), "step summary differs")
        if paired:
            require([k, sum(now)] == summary["costs"][len(out)], "batch cost")
        else:
            require(sum(now) == summary["calls"][token]["before"], "single cost")
        improved = sum(a > b for a, b in zip(original, now, strict=True))
        out.append({"k": k, "added": intern(added), "totalCm": sum(now),
                    "stepHits": len(changes), "improved": improved, "changes": changes})
        old = now
    return out


def allocation(folder, base, original, panel, frontier):
    pins = panel["uncompressed_sha256"]
    raw = checked(folder / "priority.csv.gz", pins["priority.csv"], unpack=True)
    table = csv.reader(StringIO(raw.decode("ascii")))
    require(next(table)[:6] == ["budget", "minimum_cm", "ratio_num", "ratio_den",
                                 "minimax_then_total_cm", "premium_cm"], "priority columns")
    curve = encode_priority([int(x) for x in r[:6]] for r in table)
    raw = checked(folder / "250m.jsonl.gz", frontier["tables"]["250m"]["archive"])
    records = [parse(line) for line in gzip.decompress(raw).splitlines()]
    pairs = [r[:2] for r in records]
    digest = sha256((packed(pairs)+"\n").encode()).hexdigest()
    require(align(base, pairs, [x[2] for x in records]) == [b[2] for b in base]
            and align(base, pairs, [x[3][0][1] for x in records]) == original,
            "different 250 m curves")

    raw = checked(folder / "allocations.json.gz", pins["allocations.json"], unpack=True)
    chosen = [e for e in parse(raw)["250m"] if e["cap"] == 18300]
    require(len(chosen) == 2 and {e["objective"] for e in chosen} == {"worst", "total"}
            and all(e["pair_digest"] == digest for e in chosen), "allocation order")
    comparison = parse(gzip.decompress(checked(folder / "comparison.json.gz", COMPARISON)))
    require(comparison["order"] == digest and comparison["budget"] == 18300,
            "comparison order")
    limited, = [e for e in comparison["selected"]["shortest"] if e["tolerance"] == 51813]
    detail = {}
    for entry in [*chosen, limited]:
        choices = entry["proof"]["choices"]
        rows = [[q, dict(r[3])[q]] for q, r in zip(choices, records, strict=True)]
        detail[entry.get("objective", "limited")] = align(base, pairs, rows)
    return {"priority": curve, "detail": detail}


def extract(folder, base, roads):
    """All metadata are linked to the original 94,259-chain index."""
    source = {name: parse(checked(folder / (name+".json"), pin)) for name, pin in PINS.items()}
    require(all(doc["index"] == INDEX_SHA for name, doc in source.items() if name != "panel"),
            "mismatched index")
    widths = [[seg[1] for seg in chain] for _, _, chain in roads]
    widths_hash = sha256((packed(widths)+"\n").encode()).hexdigest()
    require(len(widths) == 94259 and sum(map(len, widths)) == 572680 and
            all(widths_hash == source[k]["sha256"]["widths"] for k in ("upgrades", "batches")),
            "wrong physical widths")
    items, lookup = [], {}

    def intern(triples):
        ids = []
        for record in intervals(widths, triples, CAP):
            key = tuple(record)
            if key not in lookup:
                lookup[key] = len(items)
                items.append(record)
            ids.append(lookup[key])
        return ids

    start = base["plans"]["250m"]
    choices = orders(folder, source["common"], source["nested"], start["reports"], intern)
    baseline = [r[0] for r in start["trips"]]
    trips = base["base"]
    upgrade = {
        "singles": purchases(folder, trips, baseline, source["upgrades"], intern, False),
        "pairs": purchases(folder, trips, baseline, source["batches"], intern, True),
    }
    example = source["upgrades"]["rules"]["250m"]["joint"]["best_same"]
    upgrade["example"] = {"added": intern(example["reports"]), "alone": example["singles"],
                          "gain": example["total"], "hits": example["hits"]}
    data = {
        "version": 1, "index": INDEX_SHA, "intervals": items,
        "order": choices, "upgrade": upgrade,
        "allocation": allocation(folder, trips, baseline, source["panel"], source["frontiers"]),
    }
    return data, {r[0] for r in items}
