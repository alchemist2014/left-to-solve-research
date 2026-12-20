"""Exact end-to-end check over all advertised finite graph families."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from itertools import permutations, product
import json
from multiprocessing import get_context
from pathlib import Path

from .exhaustive import distances, graph_words
from .expected import expected as bridge_mean
from .chain import expected as nested_mean


def batch(args):
    n, weights, prefix, budget, nested = args
    expected = nested_mean if nested else bridge_mean
    out, worst = Counter(), (F(0), ())
    for g, failed in graph_words(n, weights, prefix):
        out['assignments'] += 1
        dt, sentinel = distances(n, g.edges, failed)
        d0 = distances(n, g.edges, ())[0] if failed else dt
        k = {'exact': len(failed), 'loose': min(len(failed)+1,len(g.edges)),
             'unknown': None}[budget]
        for s, t in permutations(range(n), 2):
            opt = dt[s][t]
            if opt == sentinel:
                out['unreachable_pairs'] += 1
                continue
            out['feasible_pairs'] += 1
            try:
                cost, stats = expected(g, s, t, failed, d0[s][t], opt, k)
            except Exception as exc:
                raise RuntimeError((g.edges, failed, s, t, k)) from exc
            out.update(stats)
            if cost/opt > worst[0]:
                worst = cost/opt, (g.edges, sorted(failed), s, t, str(cost), opt)
    return out, worst


def run_set(n, weights, budget, executor, nested=False):
    alphabet = (0, *weights, *(-w for w in weights))
    size = min(n*(n-1)//2, 3)
    work = [(n, weights, p, budget, nested) for p in product(alphabet, repeat=size)]
    rows = map(batch, work) if executor is None else executor.map(batch, work)
    out, worst = Counter(), (F(0), ())
    for stats, bad in rows:
        out.update(stats)
        if bad[0] > worst[0]:
            worst = bad
    assert out['assignments'] == len(alphabet)**(n*(n-1)//2)
    assert out['feasible_pairs'] + out['unreachable_pairs'] == n*(n-1)*out['assignments']
    return dict(policy="nested" if nested else "bridge",
                n=n, weights=weights, budget=budget, **out, max_ratio=str(worst[0]),
                witness=worst[1])


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--nested", action="store_true", help="test both nested decisions and the initial mixture")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    cases = [(n, (1, 2, 8), b) for b in ("exact", "loose", "unknown") for n in (2,3)]
    if args.full:
        cases.extend([(4, (1,8), "loose"), (4, (1,8), "unknown"),
                      (4, (1,2,8), "exact"), (5, (1,), "exact")])
    records = []
    def execute(pool):
        for n, weights, budget in cases:
            rec = run_set(n, weights, budget, pool, args.nested)
            records.append(rec)
            print(json.dumps(rec, sort_keys=True), flush=True)
            if args.output:
                args.output.write_text(json.dumps(records, sort_keys=True, indent=2) + "\n")
    if args.jobs == 1:
        execute(None)
    else:
        with ProcessPoolExecutor(args.jobs, mp_context=get_context("spawn")) as pool:
            execute(pool)


if __name__ == "__main__":
    main()
