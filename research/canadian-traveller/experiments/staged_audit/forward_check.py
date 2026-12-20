"""Alternative forward replay of the 250 m profile and the two nesting obstructions."""

import argparse
from collections import Counter, defaultdict
import gzip
from functools import cache
from hashlib import file_digest, sha256
from io import StringIO
from itertools import accumulate, chain, product
import json
from pathlib import Path
import subprocess

INDEX = Path("experiments/local/shared-audit/index.txt")
DIGEST = "1fc808e284b741ae62dfc202b0e0cf71ff253d568758be806d3d4716bf4be8f9"
RESULTS = Path("experiments/results")
COMMON = RESULTS / "staged/common"
NESTED = RESULTS / "staged/nested"
SHARED = RESULTS / "shared"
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


def ensure(condition, message):
    if not condition:
        raise ValueError(message)


def natural(x):
    return type(x) is int and x >= 0


@cache
def pins():
    hashes = {
        SHARED
        / "250m-lower.json.gz": "32b19d567c9c4c707834a76512c4955dac7cd67c5bec5520cfd2de39425b09c2",
        SHARED
        / "250m-plan.json.gz": "d04071da1ed0f97fb02d2c636b79f318aa09bd1d79763cd6e627facbc563b0df",
    }
    for directory, expected in (
        (COMMON, "5eef29250c4da2fdb1ae305f07fe8b1c723e1d2ad4011efcc125feb24d01feea"),
        (NESTED, "dd101227e9eba25b6ff9684cb94334140d131899e3e419321c4aeeaac0beb6c0"),
    ):
        record = directory.with_suffix(".json").read_bytes()
        ensure(sha256(record).hexdigest() == expected, "changed input receipt")
        hashes.update(
            {directory / f: d for f, d in json.loads(record)["digests"].items()}
        )
    return hashes


def read(path):
    def unique(rows):
        result = dict(rows)
        ensure(len(rows) == len(result), "duplicate JSON key")
        return result

    data = path.read_bytes()
    ensure(sha256(data).hexdigest() == pins().get(path), "changed certificate")
    return json.loads(gzip.decompress(data), object_pairs_hook=unique)


def geometry(index):
    with index.open("rb") as file:
        ensure(file_digest(file, "sha256").hexdigest() == DIGEST, "wrong index")
        file.seek(0)
        _, m, sites, _ = map(int, next(file).split())
        keys = {int(next(file).split()[0]) for _ in range(sites)}
        lengths, arcs = [], []
        for e in range(m):
            _, _, _, *links = map(int, next(file).split())
            lengths.append(links[1::3])
            for bit in (1, 2):
                if all(p & bit for p in links[2::3]):
                    arcs.append((e, bit == 2))
    return keys, lengths, arcs


class Batch:
    """Serialize independent path questions. Every emitted claim must be checked."""

    def __init__(self):
        self.text = StringIO()
        self.records = self.claims = self.entries = 0

    def start(self, tag, hold, physical=False):
        self.records += 1
        print("A" if physical else "L", tag, len(hold), *hold, file=self.text)

    def claim(self, b, s, t, quote, unit, free, rules, rates):
        self.claims += 1
        self.entries += len(rates)
        print(
            "C",
            s,
            t,
            b,
            quote,
            unit,
            free,
            len(rules),
            *chain.from_iterable(rules),
            len(rates),
            *chain.from_iterable(rates),
            file=self.text,
        )

    def replay(self, label, args):
        proc = subprocess.run(
            [args.checker.resolve(), args.index],
            input=self.text.getvalue(),
            capture_output=True,
            text=True,
        )
        ensure(proc.returncode == 0, label + " failed " + proc.stderr.strip())
        answer = json.loads(proc.stdout)
        for key in ("records", "claims", "entries"):
            ensure(answer[key] == getattr(self, key), "incomplete forward run")
        print(label, json.dumps(answer, sort_keys=True), flush=True)


def coverage(widths, left, right):
    """Greedily cover the marked ends, possibly spanning the intervening gap."""
    count = stop = 0
    for j, width in enumerate(widths):
        if j < stop or left <= j < len(widths) - right:
            continue
        count += 1
        stop = j + 1
        while stop < len(widths) and width + widths[stop] <= 25000:
            width += widths[stop]
            stop += 1
    return count


def initial(batch, lengths, arcs):
    """Zero allowance uses physical suffix prices on directed arcs."""
    p = read(SHARED / "250m-lower.json.gz")
    den = p["den"]
    ensure(natural(den) and den, "bad zero-allowance denominator")
    hold = {a for _, _, _, entries in p["claims"] for a, k, w in entries}
    batch.start("physical", hold, physical=True)
    loads = defaultdict(lambda: [Counter(), Counter()])
    total = 0
    for s, t, quote, entries in p["claims"]:
        rates = [(a, k - 1, w) for a, k, w in entries]
        batch.claim(0, s, t, quote, 0, 0, [], rates)
        total += quote
        for a, k, w in entries:
            e, reverse = arcs[a]
            loads[e][reverse][k] += w
    # Any report set pays some greatest threshold at each end, or zero.
    for e, (end, start) in loads.items():
        excess = 0
        for left, right in product([0, *start], [0, *end]):
            paid = sum(p for k, p in end.items() if k <= right)
            paid += sum(p for k, p in start.items() if k <= left)
            excess = max(excess, paid - den * coverage(lengths[e], left, right))
        total -= excess
    ensure(total > (H[0] - 1) * den, "insufficient initial price")


def tail(batch, lengths):
    p = read(COMMON / "chain8.json.gz")
    hold = {e for s, t, quote, entries in p["pack"] for e, w in entries}
    batch.start("tail", hold)
    loads = Counter()
    totals = Counter()
    for s, t, quote, entries in p["pack"]:
        rates = []
        for e, w in entries:
            loads[e] += w
            rates.extend((e, j, w) for j in range(len(lengths[e])))
        batch.claim(8, s, t, quote, 0, 0, [], rates)
        peak = max(w for _, w in entries)
        for b in range(8, 25):
            totals[b] += max(0, quote - b * peak)
    den = max(loads.values())
    ensure(all(totals[b] > (H[b] - 1) * den for b in range(8, 25)), "weak tail")


class Tree:
    def __init__(self, batch, caps, keys, lengths, fixed=None, waivers=0):
        self.batch, self.caps, self.keys, self.lengths = batch, caps, keys, lengths
        self.fixed, self.waivers = fixed, waivers
        self.margins = []

    def visit(self, node, path=(), allowed=None):
        if "split" in node:
            ensure(set(node) == {"split", "0", "1"}, "missing binary case")
            row = node["split"]
            b, s, t, e, j = row if self.fixed is None else [self.fixed, *row]
            ensure(
                all(map(natural, (b, s, t, e, j)))
                and b < 25
                and s in self.keys
                and t in self.keys
                and s != t
                and j < len(self.lengths[e]),
                "bad split",
            )
            for side in range(2):
                self.visit(node[str(side)], path + ((b, s, t, e, j, side),), allowed)
        elif "support" in node:
            ensure(allowed is None and self.fixed is None, "bad support test")
            kept = self.price(node["support"], path, None, restrict=True)
            self.visit(node["next"], path, kept)
        else:
            self.price(node, path, allowed)

    def charges(self, leaf, path):
        free = leaf.get("free", self.waivers)
        unit_load, loads, value = Counter(), defaultdict(Counter), 0
        for row in leaf["terms"]:
            b, s, t, quote, unit, fees = (
                row if self.fixed is None else [self.fixed, *row]
            )
            ensure(
                all(map(natural, (b, s, t, quote, unit, free))) and free <= b < 25,
                "bad path request",
            )
            conditions = [item[3:] for item in path if item[:3] == (b, s, t)]
            self.batch.claim(b, s, t, quote, unit, free, conditions, fees)
            peak = unit
            unit_load[b] += unit
            for e, j, w in fees:
                loads[e, j][b] += w
                peak = max(peak, w)
            value += quote - (b - free) * peak
        return unit_load, loads, value

    def price(self, leaf, path, allowed, restrict=False):
        pairs = leaf["weights"] if self.fixed is None else [(self.fixed, leaf["den"])]
        weights = Counter(dict(pairs))
        ensure(
            len(weights) == len(pairs)
            and sum(weights.values()) > 0
            and all(natural(b) and b < 25 and natural(w) for b, w in pairs),
            "weights",
        )
        hold = set(leaf["hold"])
        tag = str(self.fixed or "nested") + "-" + "".join(str(r[-1]) for r in path)
        self.batch.start(tag, hold)
        default, loads, value = self.charges(leaf, path)
        ensure(set(default) <= weights.keys(), "price without stage")

        def excess(charges):
            net = (charges[b] - weights[b] for b in range(25))
            return max(accumulate(net, initial=0))

        if allowed is None:
            ensure(excess(default) == 0, "positive default excess")
        else:
            ensure(all(e in hold for e, j in allowed), "unreserved eligible level")
        correction = sum(
            excess(loads[k]) for k in (loads if allowed is None else allowed)
        )
        bound = sum(weights[b] * self.caps[b] for b in range(25))
        margin = value - correction - bound
        if restrict:
            threshold = weights[0] + margin
            ensure(
                set(weights) == {0} and margin <= 0 and default[0] < threshold,
                "unsupported first-list restriction",
            )
            return {key for key, load in loads.items() if load[0] >= threshold}
        ensure(margin > 0, "insufficient price at " + tag)
        self.margins.append(margin)


def profile(args, keys, lengths, arcs):
    batch = Batch()
    initial(batch, lengths, arcs)
    for b in range(1, 8):
        proof = read(COMMON / f"lower{b}.proof.gz")
        ensure(proof["budget"] == b, "mislabelled profile tree")
        tree = Tree(batch, [h - 1 for h in H], keys, lengths, b, proof.get("free", 0))
        tree.visit(proof["root"])
    tail(batch, lengths)
    batch.replay("Independent minima", args)


def nesting(args, keys, lengths):
    for name in ("additive", "frontier"):
        proof = read(NESTED / (name + ".proof.gz"))
        if name == "additive":
            caps = [h + 2 for h in H[:-1]] + [0]
        else:
            caps = [196] + [(18 * h - 1) // 17 for h in H[1:-1]] + [0]
        ensure(proof["limits"] == caps, "wrong caps")
        tree = Tree(Batch(), caps, keys, lengths)
        tree.visit(proof["root"])
        print(name, "minimum strict margin", min(tree.margins), flush=True)
        tree.batch.replay(name, args)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("--index", type=Path, default=INDEX)
    args = parser.parse_args()
    keys, lengths, arcs = geometry(args.index)
    profile(args, keys, lengths, arcs)
    nesting(args, keys, lengths)
    ensure(geometry(args.index)[0] == keys, "index changed")


if __name__ == "__main__":
    main()
