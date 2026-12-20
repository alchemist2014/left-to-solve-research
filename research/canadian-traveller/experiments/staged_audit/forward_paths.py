"""Check every archived 250 m witness from the segment and replacement index."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import file_digest
from math import inf
from pathlib import Path

from experiments.staged_audit.forward_check import (
    COMMON,
    DIGEST,
    H,
    INDEX,
    NESTED,
    SHARED,
    ensure,
    natural,
    read,
)


def reports(rows, edges):
    paid = set()
    ensure(len(set(map(tuple, rows))) == len(rows), "repeated report")
    for e, start, n in rows:
        ensure(natural(e) and natural(start) and natural(n) and n > 0, "interval")
        covered = edges[e][2][start : start + n]
        ensure(
            len(covered) == n and (n == 1 or sum(w for _, w, _ in covered) <= 25000),
            "invalid report length",
        )
        paid.update(i for i, _, _ in covered)
    return paid


def path_cost(path, edges, target, delta, start, finish):
    direct = target[start][0]
    u, length, nominal, marked, seen = start, 0, 0, set(), {start}
    for e in path:
        ensure(natural(e), "chain ID")
        i, j, steps = edges[e]
        ensure(u in (i, j), "broken route")
        v, bit, traversal = (j, 1, steps) if u == i else (i, 2, reversed(steps))
        ensure(v not in seen, "repeated vertex")
        seen.add(v)
        gap = delta.get(e, 0)
        clear, first, extra = target[u]
        recovery = clear if first != e else (clear + extra if extra >= 0 else inf)
        offset = width = 0
        reversible = True
        for raw, w, flags in traversal:
            ensure(flags & bit, "wrong direction")
            late = not reversible or length + 2 * offset + recovery > 2 * (direct + gap)
            if gap >= 0 and late:
                marked.add(raw)
                if not width or width + w > 25000:
                    nominal += 1
                    width = 0
                width += w
            offset += w
            reversible &= flags == 3
        u, length = v, length + offset
    ensure(u == finish and direct <= length <= 2 * direct, "invalid end or clear cost")
    return nominal, marked, length


def schedules():
    zero = read(SHARED / "250m-plan.json.gz")
    cases = [[s, t, d, w, [], path] for s, t, d, w, path in zero["trips"]]
    plans = {
        "independent": [dict(plan=zero["reports"], cases=cases, budget=0, span=25000)]
    }
    plans["independent"].extend(
        read(COMMON / f"upper{b}.json.gz") for b in range(1, 25)
    )
    for name in ("ratio", "additive"):
        plans[name] = [read(NESTED / name / f"upper{b}.json.gz") for b in range(25)]
    return plans


def scores(plans):
    expected = {
        "independent": (0, 1),
        "ratio": (9, Fraction(197, 188)),
        "additive": (3, Fraction(18, 17)),
    }
    for name, plan in plans.items():
        sizes = [len(p["plan"]) for p in plan] + [0]
        ensure(all(x >= h for x, h in zip(sizes, H)), "below stated optimum")
        if name != "independent":
            ensure(sizes == sorted(sizes, reverse=True), "increasing sizes")
            ensure(
                all(p["plan"] == plan[0]["plan"][:n] for n, p in zip(sizes, plan)),
                "purchase order changed",
            )
        d = max(x - h for x, h in zip(sizes, H))
        r = max(Fraction(x, h) for x, h in zip(sizes, H) if h)
        ensure((d, r) == expected[name], "incorrect frontier pair")
        print(name, sizes, "extra", d, "factor", r)


def organize(plans, prior):
    by_trip = defaultdict(list)
    for name, plan in plans.items():
        for b, p in enumerate(plan):
            ensure(p["span"] == 25000 and p["budget"] == b, "wrong plan")
            all_trips = name == "independent" and b == 0
            expected = {key for key, (k, _) in prior.items() if all_trips or k > b}
            for s, t, d, w, extra, path in p["cases"]:
                ensure(
                    natural(s)
                    and natural(t)
                    and natural(d)
                    and natural(w)
                    and len(extra) <= b,
                    "invalid override",
                )
                expected.remove((s, t))
                by_trip[s, t].append((name, b, d, w, extra, path))
            ensure(not expected, "missing override")
    return by_trip


def replay(file):
    def row():
        return list(map(int, next(file).split()))

    n, m, count, _ = row()
    sites = dict(row() for _ in range(count))
    edges = []
    for _ in range(m):
        i, j, size, *positions = row()
        ensure(len(positions) == 3 * size, "malformed chain")
        edges.append(
            (i, j, list(zip(positions[::3], positions[1::3], positions[2::3])))
        )
    for _ in sites:
        next(file)
    plans = schedules()
    prior = {(s, t): (k, p) for s, t, k, p in read(COMMON / "prior.json.gz")}
    ensure(
        set(prior) == {(s, t) for s in sites for t in sites if s != t}, "wrong panel"
    )
    by_trip = organize(plans, prior)
    paid = {
        name: [reports(p["plan"], edges) for p in plan] for name, plan in plans.items()
    }
    paths, private, late = Counter(), Counter(), Counter()
    for t, finish in sites.items():
        ensure(row() == [t], "target key")
        target = [row() for _ in range(n)]
        for s, start in sites.items():
            if s == t:
                continue
            key, size, *change = row()
            ensure(key == s and len(change) == 2 * size, "source key")
            delta = dict(zip(change[::2], change[1::2]))
            k, route = prior[s, t]
            args = edges, target, delta, start, finish
            ask, _, _ = path_cost(route, *args)
            ensure(natural(k) and ask == k <= 25, "wrong private cost")
            for name, b, d, w, extra, path in by_trip[s, t]:
                _, required, length = path_cost(path, *args)
                ensure(d == target[start][0] and w == length, "wrong path length")
                ensure(
                    required <= paid[name][b] | reports(extra, edges),
                    "missed late position",
                )
                paths[name] += 1
                private[name] += len(extra)
                late[name] += len(required)
    ensure(not file.read(), "trailing index data")
    scores(plans)
    print(
        "prior",
        len(prior),
        "paths",
        dict(paths),
        "private",
        dict(private),
        "late",
        dict(late),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=Path, default=INDEX)
    args = parser.parse_args()
    with args.index.open("rb") as file:
        ensure(file_digest(file, "sha256").hexdigest() == DIGEST, "wrong index")
        file.seek(0)
        replay(file)


if __name__ == "__main__":
    main()
