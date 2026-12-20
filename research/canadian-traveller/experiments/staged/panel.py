"""Rebuild the assignment study from the certified route frontiers."""
import argparse
import csv
from fractions import Fraction
import gzip
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import tempfile

from experiments.shared_audit.reference import require
from experiments.staged.catalog import BUDGETS, HERE, catalog, compare_previous
from experiments.staged.pool import fair_limit, optimize, restrict
from experiments.staged_audit.allocations import check_allocation, check_minimax, ties
from experiments.staged_audit.direct import premiums, priority
from experiments.staged_audit.replay import compile_cpp

PERCENT = (175, 160, 150, 145, 140, 135, 130, 125, 120, 115, 110, 105, 100)
CAPS = (915, 1830, 3660, 7320, 18300, 36600)


def _fraction(r):
    return [r.numerator, r.denominator]


def _bytes(data):
    return (json.dumps(data, separators=(',', ':'), sort_keys=True, allow_nan=False)
            + '\n').encode('ascii')


def point(curves, cap):
    return [next(q for q, _ in reversed(row) if q <= cap) for row in curves]


def metrics(table, take):
    """All sums in integral centimetres. Ties pick the first trip in file order."""
    pairs, direct, curves = table
    n = len(pairs)
    require(n == len(take) and n > 0, 'different panel length')
    clear = []
    for q, c in zip(take, curves, strict=True):
        at = dict(c)
        require(type(q) is int and q in at, 'invalid allocation')
        clear.append(at[q])
    extra = sorted(w - d for w, d in zip(clear, direct, strict=True))
    ratio = [Fraction(w, d) for w, d in zip(clear, direct)]
    largest = max(ratio)
    k = (95*n + 99)//100 - 1
    return dict(sum_cm=sum(clear), sum_extra_cm=sum(extra), sum_checks=sum(take),
                p95_extra_cm=extra[k], max_extra_cm=extra[-1],
                users=sum(v > 0 for v in take), max_checks=max(take),
                shortest=extra.count(0), above_125=sum(4*w > 5*d for w, d in zip(clear, direct)),
                within_105=sum(20*w <= 21*d for w, d in zip(clear, direct)),
                shorter=sum(w < c[0][1] for w, c in zip(clear, curves)),
                p95_ratio=_fraction(sorted(ratio)[k]), maximum=_fraction(largest),
                worst_pair=list(pairs[ratio.index(largest)]))


def ceilings(table, percent=PERCENT):
    _, direct, curves = table
    results = []
    for p in percent:
        allowed = restrict(curves, direct, Fraction(p, 100))
        missing = sum(not row for row in allowed)
        entry = dict(percent=p, missing=missing)
        if not missing:
            entry['metrics'] = metrics(table, [row[0][0] for row in allowed])
        results.append(entry)
    return results


def _validate(table, cap, mode, proof):
    pairs, direct, curves = table
    require(mode in ('total', 'worst'), 'bad objective')
    allowed = curves
    if mode == 'total':
        check_allocation(curves, cap, proof)
    else:
        check_minimax(curves, direct, cap, proof)
        limit = Fraction(*metrics(table, proof['choices'])['maximum'])
        allowed = restrict(curves, direct, limit)
    count, low, high = ties(allowed, direct, cap, proof)
    return dict(cap=cap, objective=mode, proof=proof, costs=metrics(table, proof['choices']),
                pair_digest=sha256(_bytes(pairs)).hexdigest(), optima=count,
                ceiling_range=[_fraction(low), _fraction(high)])


def record(table, cap, mode):
    _, direct, curves = table
    if mode == 'worst':
        curves = restrict(curves, direct, fair_limit(curves, direct, cap))
    return _validate(table, cap, mode, optimize(curves, cap))


def check_record(table, entry):
    rebuilt = _validate(table, entry['cap'], entry['objective'], entry['proof'])
    require(_bytes(rebuilt) == _bytes(entry), 'changed allocation')


def encode_curve(data, profile):
    stream = StringIO()
    writer = csv.writer(stream, lineterminator='\n')
    writer.writerow(['budget', 'minimum_cm', 'ratio_num', 'ratio_den', 'minimax_then_total_cm',
                     'premium_cm', 'total_optima', 'minimax_then_total_optima'])
    for k, ((r, w, count), v, t) in enumerate(zip(profile, data['unconstrained'],
                                                   data['total_counts'], strict=True)):
        require(w >= v, 'negative priority cost')
        writer.writerow([k, v, *_fraction(r), w, w - v, t, count])
    return stream.getvalue().encode('ascii')


def breakpoints(data, profile):
    premium = [w - d for (_, w, _), d in zip(profile, data['unconstrained'], strict=True)]
    changes = [(t - w, k) for k, ((_, w, _), (_, t, _)) in enumerate(zip(profile, profile[1:]))]
    largest = max(changes, default=(0, None))
    return dict(ratios=len({r for r, _, _ in profile}), budgets=len(profile),
                premium_increases=sum(a < b for a, b in zip(premium, premium[1:])),
                increases=sum(j > 0 for j, k in changes), largest_rise_cm=max(0, largest[0]),
                from_budget=largest[1] if largest[0] > 0 else None,
                maximum_premium_cm=max(premium), peak_at=premium.index(max(premium)))


def compare_file(path, data, create=False):
    """Compare content across zlib versions. Never replace a frozen file."""
    zipped = path.suffix == '.gz'
    if create and not path.exists():
        with path.open('xb') as out:
            out.write(gzip.compress(data, mtime=0) if zipped else data)
    frozen = path.read_bytes()
    require((gzip.decompress(frozen) if zipped else frozen) == data,
            'changed ' + path.name)
    return sha256(data).hexdigest()


def _compare_optimizers(data, profile, entry):
    i = entry['cap']
    ceiling, total, count = profile[i]
    if entry['objective'] == 'total':
        total, count = data['unconstrained'][i], data['total_counts'][i]
    else:
        require(entry['costs']['maximum'] == _fraction(ceiling), 'different minimax values')
    require(entry['costs']['sum_cm'] == total and count in (None, entry['optima']),
            'independent knapsack disagrees')


def study(binary, output, *, create=False):
    tables = {k: catalog(k)[1] for k in BUDGETS}
    prior = compare_previous(tables)
    totals = {}
    for label, table in tables.items():
        if label != '250m-all':
            totals[label] = [metrics(table, point(table[2], q)) for q in range(21)]
    purchases = {}
    results = {}
    data = premiums(binary, *tables['250m'][1:])
    profile = priority(binary, *tables['250m'][1:], full_table=data)
    methods = breakpoints(data, profile)
    for k in ('floor', 'required', 'first_zero', 'last_positive'):
        methods[k] = data[k]

    for name in ('250m', '250m-all'):
        table = tables[name]
        results[name] = ceilings(table)
        purchases[name] = []
        for cap in CAPS:
            for mode in ('total', 'worst'):
                entry = record(table, cap, mode)
                if name == '250m':
                    _compare_optimizers(data, profile, entry)
                purchases[name].append(entry)
                print(name, cap, mode, entry['costs']['sum_cm'], entry['costs']['maximum'],
                      entry['optima'], flush=True)

    panel = dict(comparisons=prior, uniform=totals, ceilings=results, priority=methods,
                 panel_order='destination then source, ascending integer keys',
                 trips=3660, sum_direct_cm=sum(tables['250m'][1]))
    panel['uncompressed_sha256'] = {
        'priority.csv': compare_file(output / 'priority.csv.gz', encode_curve(data, profile), create),
        'allocations.json': compare_file(output / 'allocations.json.gz', _bytes(purchases), create)
    }
    summary = (json.dumps(panel, indent=2, sort_keys=True) + '\n').encode('ascii')
    compare_file(output / 'panel.json', summary, create)
    return methods


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--create', type=Path, help='write to new files instead of comparing')
    args = parser.parse_args()
    output = args.create or HERE
    if args.create:
        output.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory() as temp:
        binary = Path(temp) / 'direct'
        compile_cpp('staged_audit/direct.cpp', binary)
        print(study(binary, output, create=bool(args.create)))


if __name__ == '__main__':
    main()
