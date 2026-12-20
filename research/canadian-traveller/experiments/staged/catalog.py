"""Pinned inputs and integer travel frontiers in destination-major order."""
from collections import Counter
import csv
import gzip
from itertools import chain

from experiments.shared_audit.reference import ROOT, require, snapshot
from experiments.shared_audit.verify import INDEX_SHA, RANGES, encode_plan, parse

RESULTS = ROOT / 'experiments' / 'results'
HERE = RESULTS / 'staged'
SHARED = RESULTS / 'shared'
BASE_SHA = '45b2397b391ce68208726ff0eb2c4f0b0970df9a0535093de4921b71169fd9b2'
TRIPS_SHA = 'd6c0ad45fe6aaaaedd38ff625043ae6fe7a3335f9e60b4228ed94e1209038a2c'
ALL = 572680  # Every retained position can be purchased as a singleton.
BUDGETS = {k: 20 for k in ('250m', 'individual', '100m', '500m', 'full')}
BUDGETS['250m-all'] = ALL


def baseline():
    path = SHARED / 'summary.json'
    require(snapshot(path) == BASE_SHA, 'changed shared summary')
    base = parse(path.read_bytes())
    require(base['index']['index'] == INDEX_SHA and
            base['index']['chains']['retained_segments'] == ALL, 'wrong graph')
    return base


def selected(label):
    """Tie all distances to the exact original shared list."""
    rule = label.removesuffix('-all')
    base = baseline()
    entry = base['panels'][rule + '-plan']
    path = SHARED / (rule + '-plan.json.gz')
    require(snapshot(path) == entry['digest'], 'changed shared plan')
    plan = parse(gzip.decompress(path.read_bytes()))
    _, metrics = encode_plan(plan, base['index']['sites'], rule)
    require(len(plan['reports']) == base['optima'][rule] and metrics['guaranteed'] == 3660,
            'changed shared panel')
    reference = {(s, t): (d, w) for s, t, d, w, _ in plan['trips']}
    return RANGES[rule], plan['reports'], reference


def rows(records, reference, budget, *, full=False):
    """A stored point is the first price attaining a new strictly smaller value."""
    pairs = sorted(reference, key=lambda p: (p[1], p[0]))
    direct, curves = [], []
    for record, pair in zip(records, pairs, strict=True):
        require(type(record) is list and len(record) == 4, 'malformed trip')
        s, t, d, curve = record
        require(all(type(v) is int for v in (s, t, d)) and (s, t) == pair
                and d == reference[pair][0] and d > 0, 'wrong pair or distance')
        require(type(curve) is list and curve, 'missing curve')
        current = []
        last, high = -1, 2 * d + 1
        for point in curve:
            require(type(point) is list and len(point) == 2, 'invalid point')
            q, w = point
            require(type(q) is int and type(w) is int
                    and last < q <= budget and d <= w < high, 'invalid price or length')
            current.append((q, w))
            last, high = q, w
        require(current[0] == (0, reference[pair][1]), 'wrong zero allowance')
        require(not full or current[-1][1] == d, 'missing direct endpoint')
        curves.append(current)
        direct.append(d)
    return pairs, direct, curves


def clipped(curves, cap):
    return [[(q, w) for q, w in row if q <= cap] for row in curves]


def configure(span, fixed, cap):
    return (f'{span} {len(fixed)}\n' + ''.join(f'{e} {i} {n}\n' for e, i, n in fixed)
            + f'{cap}\n')


def pack(table):
    """Render for the forward witness generator."""
    return ''.join(' '.join(map(str, (s, t, d, len(c), *chain.from_iterable(c)))) + '\n'
                   for (s, t), d, c in zip(*table, strict=True))


def catalog(label, folder=HERE):
    cap = BUDGETS[label]
    span, fixed, base = selected(label)
    with gzip.open(folder / f'{label}.jsonl.gz', 'rb') as f:
        table = rows(map(parse, f), base, cap, full=(cap == ALL))
    return configure(span, fixed, cap), table


def compare_previous(tables):
    """Verify each eligible single-trip comparison in the earlier experiment."""
    require(set(tables) == set(BUDGETS), 'incomplete suite')
    pairs, direct, core = tables['250m']
    for label, (p, d, c) in tables.items():
        require((p, d) == (pairs, direct), 'inconsistent experiment panels')
    require(clipped(tables['250m-all'][2], 20) == core, 'different prefix')
    old = RESULTS / 'intervals.csv'
    require(snapshot(old) == TRIPS_SHA, 'changed individual results')
    keys = dict(zip(pairs, range(len(pairs)), strict=True))
    counts = Counter()
    with old.open(encoding='ascii', newline='') as f:
        for r in csv.DictReader(f):
            key = r['range']
            rule = 'individual' if key == 'segment' else key
            i = keys[int(r['s']), int(r['t'])]
            require(int(r['opt_cm']) == direct[i], 'distances differ')
            budget = int(r['checks'])
            for label in ([rule, '250m-all'] if rule == '250m' else [rule]):
                if budget > BUDGETS[label]:
                    continue
                curve = tables[label][2][i]
                require(min(w for q, w in curve if q <= budget) <= int(r['clear_cm']),
                        'prepayment increased clear distance')
                counts[label] += 1
    require(set(counts) == set(BUDGETS), 'missing comparisons')
    return dict(counts)
