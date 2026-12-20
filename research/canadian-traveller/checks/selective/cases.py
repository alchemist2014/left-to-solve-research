"""Fixed-cap tests with both setting biases and every decision bin expanded.

All unstarred links on the new fixtures are open. Starred links have all
possible open/closed assignments. Earlier families supply explicit lists of
physical IDs which vary. Reference distances are independent of policy code.
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from itertools import permutations, product
import json
from multiprocessing import get_context
from pathlib import Path

from ctp.graph import Graph
from ..chain_cases import instance
from ..exhaustive import distances
from ..ordered_cases import optional
from ..oriented_cases import CASES as FORMER, MULTIPLIER
from .params import P, require
from .walks import MIXES, audit_case

NEW = {
    "long_reverse": optional("sa631 at245 ar4* rt245 tl5 ly5* sl985 sy980 yu100 ur240"),
    "short_reverse": optional(
        "sa642 ag4* at232 gu225 ut5 xu4 bx4* sx950 sb983 ut6 bz100 zg231"
    ),
    "through": optional(
        "sa642 ag4* at232 gu225 ut5 xu4 bx4* sx950 sb983 ut6 bz100 zg232"
    ),
    "chain_reverse": optional(
        "sa610 at245 ar4* rt245 tl170 ly5* sl825 sy820 yu50 ur150 sx810 xt30* xl220*"
    ),
    "inactive": optional(
        "sx805 xt25* xa190 aw175 wg1 gr40* rt4* gy220 yt10* sy980 sp740 pw5 sr930 st1060 sa750"
    ),
    "active": optional(
        "sx805 xt25* xa190 aw175 wg1 gr40* rt4* gy217 yt10* sy980 sp740 pw5 sr930 st1060 sa750"
    ),
    "witness": optional(
        "sP779 Pt30* Pb200* sb780 bx100 bx101 xG4 GY6 Yu3* Gu10 ut73 sY734 xr1* rz171 zv1 vx174 zy1 sz742 sy740"
    ),
    "spill": optional(
        "sx820 sa750 sy750 sd720 su740 st990 xt30* xa200* ab10 bd20* by72 yd68 df30 df31 fe8 et110* eu140 ut160"
    ),
    "clipped": optional("sx820 sa750 st990 xt30* xa170 ab10* ab20 bc20 ct190"),
    "inner": optional("sx820 sa750 sc750 st990 xt30* xa180* ab10* bt200* bc40* ct240*"),
    "chain": optional(
        "sx820 sa750 sc635 st990 xt30* xa180* ab10* bt200* bc40* ct240* br60* rt240 sr740"
    ),
    "two_stage": optional(
        "sx1640 sa1500 sc1270 st1980 xt60* xa360* ab20* bo31* bc80* co112* ot369*"
    ),
    "no_bridge": optional("sx820 sa750 st990 xt30* xa180* at200* ab20* bt220*"),
    "closed_walk": optional(
        "sP860 sX775 st1050 Pt15* Pg5* gt10* go5* ou200* ov70* uv20* Xu120*"
    ),
    "further": optional(
        "sa734 ad2* dt138* au119* uv213* vt28* vt29* su750 xt80* dx182* sx919"
    ),
    "later": optional("sa660 ad10* ad11* at220* at225* dt220* xt80* dx210* sx900"),
    "shared_gate": optional("sx900 sy920 xg10* yg10* gt10*"),
    "expensive": optional("sx870 sa750 sz880 xt30* xa208* ab10* bt210* zx10*"),
    "shortcut": optional("gt5* xg5* zg2* xu175* uw703* wn40* ns40* sx980 sz990"),
}
CASES = {**FORMER, **NEW}
UNITS = {**MULTIPLIER, "two_stage": 2}
WEIGHTS = (1, 4)
SLOTS = {
    "k4": (4, ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))),
    "parallel3": (3, ((0, 0), (0, 1), (0, 1), (1, 2), (1, 2), (0, 2))),
}
SHARDS = 32


class Scores:
    def __init__(self):
        self.count = Counter()
        self.worst = {}

    def observe(self, g, s, t, closed, cap, initial, label):
        try:
            results = audit_case(g, s, t, closed, cap, initial, self.count)
        except Exception as err:
            raise ArithmeticError(
                (label, s, t, sorted(closed), str(cap), sorted(initial))
            ) from err
        if not results:
            return
        phase = "terminal" if len(results) == 4 else "predecessor"
        for key, b in zip(("unknown", "public"), MIXES):
            actual, budget = results[b]
            ratio = F(actual, budget)
            tag = phase + "_" + key
            if tag not in self.worst or self.worst[tag][0] < ratio:
                self.worst[tag] = (
                    ratio,
                    (label, s, t, sorted(closed), str(cap), sorted(initial)),
                )

    def absorb(self, other):
        self.count.update(other.count)
        for tag, row in other.worst.items():
            if tag not in self.worst or self.worst[tag][0] < row[0]:
                self.worst[tag] = row

    def summary(self):
        return {
            "counts": dict(self.count),
            "max_cost_to_bound": {
                tag: [str(score), data] for tag, (score, data) in self.worst.items()
            },
        }


def small(name, shard):
    scores = Scores()
    count = scores.count
    n, slots = SLOTS[name]
    alphabet = (0, *WEIGHTS, *(-v for v in WEIGHTS))
    for number, letters in enumerate(product(alphabet, repeat=len(slots))):
        if number % SHARDS != shard:
            continue
        count["assignments"] += 1
        rows, failed = [], set()
        for (u, v), w in zip(slots, letters):
            if w:
                if w < 0:
                    failed.add(len(rows))
                rows.append((u, v, abs(w)))
        g = Graph(n, rows)
        closed = frozenset(failed)
        ref, never = distances(n, g.edges, closed)
        initial = frozenset()
        labels = distances(n, g.edges, initial)[0]
        for s, t in permutations(range(n), 2):
            opt, d = ref[s][t], labels[s][t]
            if opt == never:
                count["unreachable"] += 1
                continue
            count["feasible"] += 1
            caps = {F(d), F(4 * d, 3)}
            if d > P * opt:
                caps.add(F(opt))
            for cap in sorted(caps):
                scores.observe(g, s, t, closed, cap, initial, letters)
    return scores


def fixture(name, shard):
    scores = Scores()
    count = scores.count
    spec, order, variable = CASES[name]
    unit = UNITS.get(name, 1)
    g, s, t = instance(spec, order)
    require(
        len(variable) == len(set(variable))
        and all(0 <= i < len(g.edges) for i in variable),
        "bad variable IDs",
    )
    for mask in range(shard, 1 << len(variable), SHARDS):
        count["assignments"] += 1
        closed = frozenset(e for i, e in enumerate(variable) if (mask >> i) & 1)
        ref, never = distances(g.n, g.edges, closed)
        if ref[s][t] == never:
            count["unreachable"] += 1
            continue
        count["feasible"] += 1
        base = 1000 * unit
        histories = [frozenset()]
        if name in NEW or len(variable) <= 7:
            histories.extend(frozenset({e}) for e in sorted(closed))
        for initial in histories:
            labels = distances(g.n, g.edges, initial)[0]
            eps = unit * F(1, 2**96)
            caps = (base,) if initial else (base - eps, base, base + eps)
            for cap in caps:
                if P * cap < labels[s][t] <= cap:
                    scores.observe(g, s, t, closed, cap, initial, name)
                else:
                    count["outside_range"] += 1
    return scores


def _work(task):
    name, shard = task
    return (small if name in SLOTS else fixture)(name, shard)


def run(jobs=1, group="all"):
    require(type(jobs) is int and jobs > 0, "positive job count required")
    require(group in ("all", "small", "maps", "new"), "unknown group")
    names = list(NEW if group == "new" else CASES) if group != "small" else []
    if group in ("all", "small"):
        names.extend(SLOTS)
    tasks = [(name, i) for name in names for i in range(SHARDS)]
    rows = {name: Scores() for name in names}
    if jobs == 1:
        for (name, _), scores in zip(tasks, map(_work, tasks), strict=True):
            rows[name].absorb(scores)
    else:
        with ProcessPoolExecutor(jobs, mp_context=get_context("spawn")) as pool:
            for (name, _), scores in zip(tasks, pool.map(_work, tasks), strict=True):
                rows[name].absorb(scores)
    total = Counter()
    reports = {}
    for name, scores in rows.items():
        c = scores.count
        report = scores.summary()
        if name in SLOTS:
            n, slots = SLOTS[name]
            report.update(n=n, slots=slots, weights=WEIGHTS)
            pairs = n * (n - 1)
            assignments = (1 + 2 * len(WEIGHTS)) ** len(slots)
        else:
            report.update(input=CASES[name], unit=UNITS.get(name, 1))
            pairs = 1
            assignments = 1 << len(CASES[name][2])
        require(c["assignments"] == assignments, (name, "assignments"))
        require(
            c["feasible"] + c["unreachable"] == pairs * assignments, "missing cases"
        )
        require(
            c["terminal"] + c["paired"] + c["earlier"] == c["starts"] > 0,
            (name, "starts"),
        )
        require(c["starts"] + c["followed"] == c["phases"], "missing phases")
        require(c["replays"] == c["leaves"] >= 2 * c["phases"], "missing replays")
        total.update(c)
        reports[name] = report
    return dict(group=group, counts=total, networks=reports)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--group", choices=("all", "small", "maps", "new"), default="all")
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    answer = run(args.jobs, args.group)
    if args.output:
        args.output.write_text(json.dumps(answer, sort_keys=True, indent=2) + "\n")
    print(json.dumps(answer["counts"], sort_keys=True))
