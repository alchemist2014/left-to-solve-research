"""Replay certificates for nested common road reports from the project root."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
import gzip
import io
from itertools import chain
import json
from pathlib import Path
import subprocess

from experiments.shared_audit.bounds import geometry
from experiments.shared_audit.reference import CACHE, require, snapshot
from experiments.shared_audit.verify import INDEX_SHA, _run, parse
from experiments.staged.catalog import HERE, baseline
from experiments.staged_audit.common import (
    _conditions,
    _reports,
    integer,
    validate_receipt,
    vector,
    witness,
)
from experiments.staged_audit.replay import (
    RAW,
    check_directory,
    check_inputs,
    compile_cpp,
    save_receipt,
)

H = [
    188,
    156,
    132,
    112,
    92,
    76,
    64,
    53,
    42,
    35,
    29,
    25,
    21,
    17,
    14,
    12,
    10,
    8,
    7,
    6,
    5,
    4,
    3,
    2,
    1,
    0,
]
ARCHIVE = HERE / "nested"


def caps(num, den):
    """Integer ceilings imposed by any strictly better ratio."""
    require(integer(num, 1) and integer(den, 1), "bad factor")
    return [max(0, (num * h - 1) // den) for h in H]


def score(counts):
    """Return maximum absolute excess and exact maximum relative factor."""
    vector(counts, len(H))
    require(
        counts[-1] == 0
        and all(x >= y for x, y in zip(counts, counts[1:]))
        and all(n >= h for n, h in zip(counts, H)),
        "invalid schedule counts",
    )
    return (
        max(n - h for n, h in zip(counts, H)),
        max(Fraction(n, h) for n, h in zip(counts, H) if h),
    )


def frontier_limits(ratio, additive):
    """The two cap vectors whose exclusion certifies the whole frontier."""
    d_large, r_small = score(ratio)
    d_small, r_large = score(additive)
    require(0 < d_small < d_large and r_small < r_large, "wrong endpoint order")
    # Any excess of d_large or more forces a ratio at least this large.
    require(r_small == 1 + Fraction(d_large, max(H)), "insufficient ratio floor")
    strict = caps(r_large.numerator, r_large.denominator)
    return dict(
        additive=[h + d_small - 1 for h in H[:-1]] + [0],
        frontier=[H[0] + d_large - 1] + strict[1:],
    )


def inspect(proof, sites, lengths, maximum):
    """Serialize every route-price claim. Check the integer contradictions."""
    require(type(proof) is dict and set(proof) == {"limits", "root"}, "bad obstruction")
    limits = vector(proof["limits"], 26)
    require(limits[25] == 0, "nonempty last list")
    leaves = []
    result = dict(claims=0, entries=0, leaves=leaves)
    text = io.StringIO()

    def visit(node, path, eligible=None):
        require(type(node) is dict, "bad tree node")
        if "split" in node:
            require(set(node) == {"split", "1", "0"}, "incomplete split")
            b, s, t, e, j = vector(node["split"], 5)
            require(
                b < 25
                and s in sites
                and t in sites
                and s != t
                and e < len(lengths)
                and j < len(lengths[e]),
                "bad split",
            )
            for answer in (0, 1):
                visit(node[str(answer)], path + [(b, s, t, e, j, answer)], eligible)
            return
        if "support" in node:
            require(
                eligible is None and set(node) == {"support", "next"},
                "bad support test",
            )
            kept = price(node["support"], path, None, restrict=True)
            visit(node["next"], path, kept)
            return
        price(node, path, eligible)

    def price(node, path, eligible, restrict=False):
        fields = {"weights", "hold", "terms"}
        require(
            type(node) is dict and set(node) in (fields, fields | {"free"}),
            "bad fields",
        )
        free = node.get("free", 0)
        require(integer(free, 0, 4), "invalid private allowance")
        weights = {}
        for row in node["weights"]:
            b, w = vector(row, 2)
            require(b < 25 and b not in weights, "repeated or bad weight")
            weights[b] = w
        stages = sorted(weights)
        require(stages and sum(weights.values()) > 0, "zero stage weights")

        def excess_price(charges):
            debt = maximum_debt = 0
            for b in stages:
                debt += charges[b] - weights[b]
                maximum_debt = max(maximum_debt, debt)
            return maximum_debt

        conditions = {
            b: _conditions([r[1:] for r in path if r[0] == b], maximum) for b in stages
        }
        hold = node["hold"]
        require(
            type(hold) is list
            and all(integer(e, 0, len(lengths) - 1) for e in hold)
            and hold == sorted(set(hold)),
            "invalid reservations",
        )
        reserved = set(hold)
        print("L", len(hold), *hold, file=text)
        seen = set()
        loads = defaultdict(Counter)
        default = Counter()
        revenue = 0
        for b, s, t, value, unit, rates in node["terms"]:
            vector([b, s, t, value, unit], 5)
            key = b, s, t
            require(
                b in weights
                and free <= b
                and s in sites
                and t in sites
                and s != t
                and key not in seen
                and value > 0
                and unit <= 10**9
                and type(rates) is list,
                "bad claim",
            )
            seen.add(key)
            default[b] += unit
            peak = unit
            printed = set()
            for row in rates:
                e, j, w = vector(row, 3)
                require(
                    e in reserved
                    and j < len(lengths[e])
                    and (e, j) not in printed
                    and 0 < w <= 10**9,
                    "invalid or repeated toll",
                )
                printed.add((e, j))
                loads[e, j][b] += w
                peak = max(peak, w)
            clauses = sorted((e, lo, hi) for e, (lo, hi) in conditions[b][s, t].items())
            print(
                "C",
                s,
                t,
                value,
                unit,
                free,
                len(clauses),
                *chain.from_iterable(clauses),
                len(rates),
                *chain.from_iterable(rates),
                file=text,
            )
            revenue += value - (b - free) * peak
            result["claims"] += 1
            result["entries"] += len(rates)
        if eligible is None:
            require(excess_price(default) == 0, "default prices exceed prefix capacity")
        else:
            require(
                all(e in reserved for e, j in eligible), "unreserved eligible level"
            )
        # A level purchased at stage b must have been purchased at every
        # earlier stage. Its excess charge is at most the maximum prefix
        # sum of charges minus weights, with the empty prefix included.
        excess = sum(
            excess_price(charges)
            for level, charges in loads.items()
            if eligible is None or level in eligible
        )
        cap = sum(weight * limits[b] for b, weight in weights.items())
        margin = revenue - excess - cap
        record = dict(
            weights=sorted(weights.items()),
            claims=len(seen),
            revenue=revenue,
            cap=cap,
            excess=excess,
            margin=margin,
        )
        leaves.append(record)
        if restrict:
            # If the first list contains a level priced below its weight W,
            # the bound loses at least W minus its charge. A loss larger
            # than the available slack rules the level out at every stage.
            require(stages == [0] and margin <= 0, "invalid first-stage evidence")
            threshold = weights[0] + margin
            require(default[0] < threshold, "unpriced levels remain possible")
            kept = {level for level, c in loads.items() if c[0] >= threshold}
            record.update(threshold=threshold, eligible=len(kept))
            return kept
        require(margin > 0, "missing strict contradiction")
        if free:
            record["free"] = free

    visit(proof["root"], [])
    return text.getvalue(), result


def check_schedule(plans):
    require(
        all(integer(b) for b in plans) and set(plans) == set(range(25)),
        "incomplete common schedules",
    )
    first = _reports(plans[0]["plan"])
    previous = len(first)
    counts = []
    for b in range(25):
        reports = _reports(plans[b]["plan"])
        require(
            len(reports) <= previous and reports == first[: len(reports)],
            "not a nested schedule",
        )
        previous = len(reports)
        counts.append(previous)
    return counts + [0]


def read_record(path):
    return parse(gzip.decompress(path.read_bytes()))


def manifest(archive):
    """Both full schedules and both lower-bound certificates are required."""
    expected = {
        f"{kind}/upper{b}.json.gz" for kind in ("additive", "ratio") for b in range(25)
    }
    expected.update(("additive.proof.gz", "frontier.proof.gz"))
    found = {f.relative_to(archive).as_posix() for f in archive.rglob("*.gz")}
    require(found == expected, "wrong witness or certificate files")
    return {name: snapshot(archive / name) for name in sorted(expected)}


def verify(work, index, graph, vertices, archive=ARCHIVE):
    frozen = baseline()["index"]
    sites = frozen["sites"]
    receipt_path = HERE / "common.json"
    receipt = parse(receipt_path.read_bytes())
    require(
        receipt["bounds"] == [[h, h] for h in H] and receipt["index"] == INDEX_SHA,
        "missing independent optima",
    )
    prior_path = HERE / "common" / "prior.json.gz"
    wanted = {
        index: INDEX_SHA,
        graph: frozen["exported"],
        vertices: frozen["chains"]["vertices_sha256"],
        RAW: frozen["inputs"]["raw.txt"],
        prior_path: receipt["digests"]["prior.json.gz"],
        receipt_path: "5eef29250c4da2fdb1ae305f07fe8b1c723e1d2ad4011efcc125feb24d01feea",
    }
    require(
        all(snapshot(path) == digest for path, digest in wanted.items()),
        "wrong instance",
    )
    digests = manifest(archive)
    prior = read_record(prior_path)
    require(
        [(s, t) for s, t, *_ in prior]
        == [(s, t) for t in sites for s in sites if s != t],
        "missing baseline request",
    )
    lengths, _ = geometry(index)
    compile_cpp("staged_audit/branch.cpp", work / "nested_branch")
    compile_cpp("staged_audit/upper.cpp", work / "nested_upper")
    result = dict(
        index=INDEX_SHA,
        independent=H,
        digests=digests,
        common=wanted[receipt_path],
        prior=wanted[prior_path],
    )
    for name in ("ratio", "additive"):
        plans = {
            b: read_record(archive / name / f"upper{b}.json.gz") for b in range(25)
        }
        counts = check_schedule(plans)
        additional, factor = score(counts)
        payload = witness(prior, plans)
        proc = subprocess.run(
            [work / "nested_upper", graph, vertices, RAW],
            input=payload,
            text=True,
            capture_output=True,
        )
        require(proc.returncode == 0, "bad raw replay " + proc.stderr)
        audit = parse(proc.stdout)
        validate_receipt(audit, plans, 3660, 25)
        result[name] = dict(
            counts=counts,
            schedule=audit,
            maximum_extra=additional,
            factor=[factor.numerator, factor.denominator],
        )
        print(
            name,
            "accepted schedule",
            counts,
            "factor",
            factor,
            "extra",
            additional,
            flush=True,
        )

    targets = frontier_limits(result["ratio"]["counts"], result["additive"]["counts"])
    result["lower"] = {}
    for name, target in targets.items():
        proof = read_record(archive / (name + ".proof.gz"))
        require(proof["limits"] == target, "proof does not match the proposed bound")
        request, lower = inspect(proof, sites, lengths, frozen["chains"]["raw_edges"])
        verified = _run(work / "nested_branch", index, request)
        records = lower["leaves"]
        require(
            verified["claims"] == lower["claims"]
            and verified["entries"] == lower["entries"]
            and verified["leaves"] == len(records),
            "incomplete replay",
        )
        leaves = sum("threshold" not in row for row in records)
        result["lower"][name] = dict(
            verified,
            limits=target,
            records=records,
            contradictions=leaves,
            support_tests=len(records) - leaves,
        )
        print(name, "accepted obstruction", verified, flush=True)

    require(
        manifest(archive) == digests
        and all(snapshot(path) == digest for path, digest in wanted.items()),
        "changed input",
    )
    result["frontier"] = [
        dict(maximum_extra=result[name]["maximum_extra"], factor=result[name]["factor"])
        for name in ("additive", "ratio")
    ]
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--cache", default=CACHE, type=Path)
    parser.add_argument("--archive", default=ARCHIVE, type=Path)
    args = parser.parse_args()
    check_directory(args.out)
    args.out.mkdir(exist_ok=True, parents=True)
    paths = check_inputs(args.out, args.cache)
    data = verify(args.out, *paths, archive=args.archive)
    save_receipt(
        args.out / "nested.json",
        (json.dumps(data, sort_keys=True, indent=2) + "\n").encode(),
    )


if __name__ == "__main__":
    main()
