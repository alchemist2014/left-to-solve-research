"""All positive threshold levels, all split bits and independent charge tables."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
import json
from math import comb
from pathlib import Path

from ctp.corridor import certificate, corridor_thresholds
from ctp.layered import thresholds
from .layered import Bits, batch, checked_plan, need, study, tree


def profile(dag):
    """Find each fork separately, reconstructing adjacency from physical IDs."""
    out = defaultdict(list)
    heads = {}
    for e, u in dag.arcs:
        a, b, _ = dag.graph.edges[e]
        heads[e] = b if u == a else a
        out[u].append(heads[e])
    rows = {}
    for e, u in dag.arcs:
        v = heads[e]
        while len(out[v]) == 1:
            v = out[v][0]
        rows[e] = dag.h[u], dag.h[v]
    return rows


@lru_cache(maxsize=4096)
def _minimum(rows, L, size):
    choices = sorted({d for x, d in rows})
    best = 2 * size * L
    for seq in combinations_with_replacement(choices, size):
        value = max(2*size*x - sum(min(x, q) for q in seq if q <= d) for x, d in rows)
        best = min(value, best)
    return F(best, 2 * size * L)


def mesh_optimum(rows, L, size):
    if not L or not any(x for x, d in rows.values()):
        return F(0)
    return _minimum(tuple(sorted({(x, d) for x, d in rows.values() if x})), L, size)


def audit_table(dag, rows, k):
    law = corridor_thresholds(dag)
    M = 1 << law.bits
    stats = Counter()
    bag = Counter()
    for word in range(M):
        src = Bits([word] if law.bits else [], law.bits)
        bag[law.draw(src)] += 1
        src.done()
    if law.bits:
        need(tuple(sorted(set(law.levels))) == law.levels and
             all(p * dag.L in {d for x, d in rows.values()} for p in law.levels) and
             tuple(bag[p] for p in law.levels) == law.counts and sum(law.counts) == M,
             "threshold counts")
        stats["words"] = M
    else:
        need(bag == {F(1): 1} and not law.counts, "empty-law convention")
    costs = {}
    for e, (x, d) in rows.items():
        credit = sum(n * min(x, p*dag.L) for p, n in bag.items() if p*dag.L <= d)
        costs[e] = 2*x - F(credit, M)
    need(max(costs.values(), default=0) == 2 * law.cap * dag.L, "wrong cap")
    need(law.cap <= thresholds(dag).rounded_cap, "earlier mesh gave smaller maximum")
    upper = dag.L + sum(sorted(costs.values(), reverse=True)[:k])
    need(upper == certificate(dag, k), "wrong budget certificate")
    choices = {d for x, d in rows.values() if x}
    if not choices or comb(len(choices) + M - 1, M) <= 5000:
        need(mesh_optimum(rows, dag.L, M) == law.cap, "nonoptimal table")
        stats["full_mesh_comparisons"] = 1
    else:
        small = corridor_thresholds(dag, bits=2)
        need(mesh_optimum(rows, dag.L, 4) == small.cap, "nonoptimal two-bit table")
        stats["two_bit_comparisons"] = 1
    return stats, {p: F(n, M) for p, n in bag.items()}, costs


def check(graph, s, t, closed, directed):
    plan = checked_plan(graph, s, t, directed)
    if plan is None:
        return Counter(no_plan=1), None
    dag, routes, tail, head, h = plan
    active = closed & tail.keys()
    promised = any(not closed.intersection(p) for p in routes)
    rows = profile(dag)
    stats, law, costs = audit_table(dag, rows, len(active))
    stats.update(promised=int(promised), exhausted=int(not promised), routes=len(routes))
    levels = {F(x, dag.L) for x, d in rows.values() if x} | {F(1)}
    need(law.keys() <= levels, "missing threshold")
    mean = F(0)
    for p in sorted(levels):
        distance, charge, leaves, actions = tree(dag, closed, p, routes, tail, head, promised, True)
        stats.update(thresholds=1, leaves=leaves, actions=actions)
        if promised:
            z = p * dag.L
            limit = sum(2*x - (min(x,z) if z <= d else 0)
                        for e, (x,d) in rows.items() if e in active)
            need(2*charge <= limit, "promoted per-threshold bound")
            mean += distance * law.get(p, 0)
    if not promised:
        return stats, None
    need(mean <= dag.L + sum(costs[e] for e in active), "averaged bound")
    if not active:
        return stats, None
    excess = (mean / dag.L - 1) / len(active)
    witness = dict(graph=graph.edges, s=s, t=t, closed=sorted(closed), L=dag.L,
                   directed=directed, mean=str(mean), slope=str(excess))
    return stats, (excess, witness)


def verify_batch(items):
    return batch(items, verifier=check)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--full", action="store_true")
    cli.add_argument("--jobs", type=int, default=1, choices=range(1, 13))
    cli.add_argument("--output", type=Path)
    args = cli.parse_args()
    result = study(args.full, args.jobs, verify_batch=verify_batch)
    if args.output:
        args.output.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
