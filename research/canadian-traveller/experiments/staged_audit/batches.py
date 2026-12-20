"""Re-evaluate all two-report choices after each purchase on the 250 m panel."""
import argparse
import json
from pathlib import Path
import time

from experiments.shared_audit.reference import CACHE, require, snapshot
from experiments.shared_audit.verify import INDEX_SHA
from experiments.staged.catalog import HERE, catalog, selected
from experiments.staged.upgrades import after, best, pick, report_totals, validate
from experiments.staged_audit.replay import check_directory, save_receipt
from experiments.staged_audit.upgrades import Archive, execute


def advance(records, left):
    """Prefer one report on an exact tie, then the smallest representative."""
    if left >= 2:
        score, prices = pick(records)
        if score['pair'] > score['single']:
            return score['leading'][0]['reports'], prices, 'pair'
    single = best(report_totals(records))
    if left and single is not None:
        return [single], after(records, single), 'single'
    return [], [r[2] for r in records], 'none'


def trace(get, initial, limit):
    require(type(limit) is int and limit >= 0, 'invalid allowance')
    plan = []
    steps = []
    expected = initial
    costs = [[0, sum(initial)]]
    while True:
        left = limit - len(plan)
        ledger = get(tuple(plan), left)
        require([r[2] for r in ledger] == expected, 'changed costs on fresh replay')
        if not left:
            break
        chosen, costs_next, mode = advance(ledger, left)
        if not chosen:
            break
        require(all(a >= b for a, b in zip(expected, costs_next, strict=True)),
                'trip got longer')
        gain = sum(expected)-sum(costs_next)
        plan.extend(chosen)
        require(len(set(plan)) == len(plan) <= limit and gain > 0, 'bad step')
        steps.append(dict(offers=chosen, mode=mode, saved=gain,
                          hits=sum(a > b for a, b in zip(expected, costs_next))))
        expected = costs_next
        costs.append([len(plan), sum(expected)])
    return dict(plan=plan, steps=steps, costs=costs,
                improved=sum(a > b for a, b in zip(initial, expected, strict=True)))


def experiment(root, cache=None):
    audit = Archive(root/'batches', cache)
    cap, original, _ = selected('250m')
    _, (trips, direct, curves) = catalog('250m')
    start = time.monotonic()

    def get(plan, left):
        key = 'purchases-%02d' % len(plan)
        both = left >= 2

        def compute():
            return execute(audit.bins, audit.index, cap, [*original, *plan], trips, both)
        ledger = audit.entry(key, compute)
        validate(ledger, trips, [row[2] for row in ledger], direct, audit.p, cap)
        if not both:
            require(all(not row[4] for row in ledger), 'unexpected second allowance')
        print(key, round(time.monotonic()-start, 2), 'seconds', flush=True)
        return ledger

    result = trace(get, [c[0][1] for c in curves], 25)
    if audit.full:
        require(snapshot(audit.index) == INDEX_SHA, 'changed replacement index')
    require({p.name for p in audit.folder.iterdir()} == {k+'.json.gz' for k in audit.files},
            'unexpected batches')
    return dict(result, sha256=audit.files, index=INDEX_SHA)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, help='recompute both searches in a scratch directory')
    parser.add_argument('--cache', type=Path, default=CACHE)
    args = parser.parse_args()
    if args.out:
        check_directory(args.out)
    result = experiment(args.out or HERE, args.cache if args.out else None)
    data = (json.dumps(result, sort_keys=True, indent=2) + '\n').encode()
    name = 'batches.json'
    if args.out:
        save_receipt(args.out/name, data)
    else:
        require(data == (HERE/name).read_bytes(), 'batch receipt changed')
    print(result['costs'])


if __name__ == '__main__':
    main()
