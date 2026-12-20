"""Certify the common list size when a known trip may ask for extra reports.

All prices, depths and physical lengths passed to the verifiers are integers.
No numerical optimizer or route catalogue is needed for these checks.
"""
import argparse
from collections import Counter, defaultdict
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
from experiments.staged_audit.replay import (RAW, check_directory, check_inputs, compile_cpp,
                                             save_receipt)

SPAN = 25000
PROOFS = HERE / 'common'


def integer(v, lo=0, hi=10**15):
    return type(v) is int and lo <= v <= hi


def vector(row, n):
    require(type(row) is list and len(row) == n and all(integer(v) for v in row),
            'invalid integer sequence')
    return row


def increment(widths, span):
    """Report counts for successive prefixes, via a last-interval DP."""
    require(integer(span), 'invalid span')
    costs = [0]
    rises = []
    for j, w in enumerate(widths):
        require(integer(w, 1), 'invalid width')
        best = costs[-1]  # the last position may always be a singleton
        for i in range(j-1, -1, -1):
            w += widths[i]
            if w > span:
                break
            best = min(best, costs[i])
        if 1 + best > costs[-1]:
            rises.append(j + 1)
        costs.append(1 + best)
    return rises


def claims(data, lengths, arcs, sites):
    """Expand each constant chain rate into directional threshold tolls."""
    require(type(data) is dict and set(data) == {'span', 'budget', 'pack'}
            and integer(data['span']) and data['span'] == SPAN
            and integer(data['budget'], 1, 24) and type(data['pack']) is list
            and data['pack'], 'invalid rate table')
    directions = defaultdict(list)
    for a, (e, rev) in enumerate(arcs):
        directions[e].append((a, rev))
    requests = io.StringIO()
    pairs, earnings, charges, terms = set(), [], Counter(), 0
    for s, t, m, rates in data['pack']:
        require(integer(s) and integer(t) and s in sites and t in sites and s != t
                and (s, t) not in pairs and integer(m, 1) and type(rates) is list
                and rates, 'invalid claim')
        pairs.add((s, t))
        seen, trip, peak = set(), [], 0
        for row in rates:
            e, z = vector(row, 2)
            require(e in directions and e not in seen and integer(z, 1, 10**9), 'bad rate')
            seen.add(e)
            peak = max(peak, z)
            charges[e] += z
            for a, rev in directions[e]:
                # Scan from the exit towards the entry.
                widths = lengths[e] if rev else lengths[e][::-1]
                trip.extend((a, q, z) for q in increment(widths, SPAN))
        earnings.append((m, peak))
        terms += len(trip)
        print('W', s, t, m, len(trip), *chain.from_iterable(trip), file=requests)
    return requests.getvalue(), terms, earnings, max(charges.values())


def _conditions(path, maximum):
    constraints = defaultdict(dict)
    for s, t, e, j, present in path:
        lo, hi = constraints[s, t].get(e, (0, maximum))
        if present:
            lo = max(lo, j+1)
        else:
            hi = min(hi, j)
        require(lo <= hi, 'inconsistent branch')
        constraints[s, t][e] = lo, hi
    return constraints


def _leaf(node, limits, b, free, sites, lengths, requests):
    fields = {'den', 'hold', 'terms'}
    free = node.get('free', free)
    require(set(node) in (fields, fields | {'free'}) and integer(free, 0, min(b, 4))
            and integer(node['den'], 1)
            and type(node['terms']) is list and node['terms'], 'invalid leaf')
    den = node['den']
    ids = node['hold']
    require(type(ids) is list and all(integer(e, 0, len(lengths)-1) for e in ids)
            and sorted(set(ids)) == ids, 'invalid reservations')
    reserved = set(ids)
    print('L', len(ids), *ids, file=requests)
    loads, seen = Counter(), set()
    num = entries = units = 0
    for s, t, value, unit, rates in node['terms']:
        require(integer(s) and integer(t) and s in sites and t in sites and s != t
                and (s, t) not in seen and integer(value, 1) and integer(unit, 0, 10**9)
                and type(rates) is list, 'invalid conditional claim')
        seen.add((s, t))
        units += unit
        peak = unit
        priced = set()
        for row in rates:
            e, j, w = vector(row, 3)
            require(e in reserved and j < len(lengths[e]) and (e, j) not in priced
                    and integer(w, 1, 10**9), 'invalid conditional toll')
            priced.add((e, j))
            loads[e, j] += w
            peak = max(peak, w)
        ranges = sorted((e, lo, hi) for e, (lo, hi) in limits[s, t].items())
        print('C', s, t, value, unit, free, len(ranges), *chain.from_iterable(ranges),
              len(rates), *chain.from_iterable(rates), file=requests)
        num += value - (b - free)*peak
        entries += len(rates)
    require(units <= den, 'unreserved chain load exceeds capacity')
    # Each binary common slot can incur the excess at most once.
    num -= sum(max(0, z-den) for z in loads.values())
    return num, den, len(seen), entries


def inspect_tree(tree, sites, lengths, physical):
    """Split the space of candidate witness paths into exhaustive branches."""
    fields = {'budget', 'goal', 'root'}
    require(type(tree) is dict and set(tree) in (fields, fields | {'free'}), 'bad tree')
    b, goal, free = tree['budget'], tree['goal'], tree.get('free', 0)
    require(integer(b, 1, 24) and integer(goal, 1, 188) and integer(free, 0, min(b, 4)),
            'invalid branch budget')
    req = io.StringIO()
    stack = [(tree['root'], ())]
    leaves = []
    while stack:
        node, path = stack.pop()
        require(type(node) is dict, 'invalid node')
        if 'split' in node:
            require(set(node) == {'split', '0', '1'}, 'every split requires both children')
            s, t, e, j = vector(node['split'], 4)
            require(s in sites and t in sites and s != t and e < len(lengths)
                    and j < len(lengths[e]), 'invalid split')
            for side in (1, 0):
                stack.append((node[str(side)], path + ((s, t, e, j, side),)))
        else:
            leaves.append(_leaf(node, _conditions(path, physical), b, free, sites, lengths, req))
    bound = min(-(-n // d) for n, d, _, _ in leaves)
    require(bound >= goal, 'insufficient branch bound')
    return req.getvalue(), dict(leaves=len(leaves), claims=sum(x[2] for x in leaves),
                                entries=sum(x[3] for x in leaves), lower=bound,
                                fractions=[[n, d] for n, d, _, _ in leaves])


def _reports(rows):
    require(type(rows) is list and all(vector(r, 3)[2] > 0 for r in rows)
            and len(set(map(tuple, rows))) == len(rows), 'invalid or duplicate interval')
    return rows


def _path(row):
    require(type(row) is list and row and all(integer(e) for e in row)
            and len(set(row)) == len(row), 'invalid route')
    return row


def witness(reference, plans):
    """Replay every unchanged trip once. Check the remaining trips per budget."""
    out = io.StringIO()
    print(len(plans), file=out)
    overrides = {}
    for b, plan in plans.items():
        require(integer(b, 0, 24) and set(plan) == {'span', 'budget', 'cases', 'plan'}
                and integer(plan['span']) and plan['span'] == SPAN
                and integer(plan['budget']) and plan['budget'] == b, 'wrong schedule')
        reports = _reports(plan['plan'])
        print(b, len(reports), file=out)
        for r in reports:
            print(*r, file=out)
        cases = overrides[b] = {}
        require(type(plan['cases']) is list, 'missing case list')
        for s, t, direct, length, extra, path in plan['cases']:
            require(integer(s) and integer(t) and s != t and (s, t) not in cases
                    and integer(direct, 1) and integer(length, direct, 2*direct)
                    and len(_reports(extra)) <= b, 'invalid or duplicate override')
            cases[s, t] = direct, length, extra, _path(path)
    previous = (-1, -1)
    for s, t, nominal, base in reference:
        require(integer(s) and integer(t) and s != t and (t, s) > previous and integer(nominal),
                'wrong prior order or price')
        previous = t, s
        print(s, t, nominal, len(_path(base)), *base, file=out)
        for b, cases in overrides.items():
            if nominal > b:
                require((s, t) in cases, 'missing override')
                d, w, extra, path = cases.pop((s, t))
                print(b, s, t, d, w, len(extra), *chain.from_iterable(extra),
                      len(path), *path, file=out)
    require(not any(overrides.values()), 'unexpected override')
    return out.getvalue()


def validate_receipt(receipt, plans, trips, maximum):
    require(receipt['trips'] == trips and receipt['maximum'] == maximum
            and receipt['overrides'] == sum(len(p['cases']) for p in plans.values()),
            'incorrect panel size')
    found = {}
    for row in receipt['plans']:
        b, r, n, total = vector(row, 4)
        require(b in plans and b not in found and r == len(plans[b]['plan'])
                and n == len(plans[b]['cases'])
                and total == sum(len(case[4]) for case in plans[b]['cases']),
                'incorrect or duplicate plan receipt')
        found[b] = r
    require(found.keys() == plans.keys(), 'incomplete plan replay')
    return found


def endpoints(lower, upper):
    """One common interval can be moved into each separate personal list."""
    require(len(lower) == len(upper) > 0, 'wrong number of budgets')
    lo, hi = lower[:], upper[:]
    for i in range(1, len(lo)):
        hi[i] = min(hi[i], max(0, hi[i-1]-1))
    for i in range(len(lo)-2, -1, -1):
        if lo[i+1]:
            lo[i] = max(lo[i], lo[i+1]+1)
    require(all(0 <= x <= y for x, y in zip(lo, hi)), 'contradictory lower and upper witnesses')
    return [[x, y] for x, y in zip(lo, hi)]


def _read(path, digests):
    import hashlib
    data = path.read_bytes()
    digests[path.name] = hashlib.sha256(data).hexdigest()
    return parse(gzip.decompress(data))

def verify(work, index, graph, vertices, proofs=PROOFS):
    """Include every archived claim and an explicit schedule at each cap."""
    frozen = baseline()
    require(snapshot(index) == INDEX_SHA, 'wrong replacement table')
    require(snapshot(graph) == frozen['index']['exported']
            and snapshot(vertices) == frozen['index']['chains']['vertices_sha256']
            and snapshot(RAW) == frozen['index']['inputs']['raw.txt'], 'wrong road input')
    lengths, arcs = geometry(index)
    sites = frozen['index']['sites']
    digests = {}
    prior = _read(proofs / 'prior.json.gz', digests)
    require([(s, t) for s, t, _, _ in prior] == [(s, t) for t in sites for s in sites if s != t],
            'wrong baseline trips')
    plans = {}
    for b in range(1, 25):
        plans[b] = _read(proofs / f'upper{b}.json.gz', digests)
    compile_cpp('staged_audit/upper.cpp', work / 'upper')
    p = subprocess.run([work / 'upper', graph, vertices, RAW], input=witness(prior, plans),
                       text=True, capture_output=True)
    require(p.returncode == 0, 'upper certificate rejected ' + p.stderr)
    receipt = parse(p.stdout)
    listed = validate_receipt(receipt, plans, 3660, 25)
    price = frozen['optima']['250m']
    upper = [price, *(listed[b] for b in range(1, 25)), 0]
    lower = [price] + [0]*25
    print('Verified schedules', upper, flush=True)
    weights = {}
    compile_cpp('shared_audit/prices.cpp', work / 'prices')
    for path in sorted(proofs.glob('chain*.json.gz')):
        data = _read(path, digests)
        require(path.name == f"chain{data['budget']}.json.gz", 'mislabelled prices')
        request, count, rates, den = claims(data, lengths, arcs, sites)
        check = _run(work / 'prices', index, request)
        require(check['claims'] == len(rates) and check['entries'] == count, 'partial rate check')
        numerators = [sum(max(0, r-b*w) for r, w in rates) for b in range(26)]
        for b, v in enumerate(numerators):
            lower[b] = max(lower[b], -(-v // den))
        weights[path.name] = dict(denominator=den, numerators=numerators, proof=check)
        print(path.name, check['claims'], 'prices checked', flush=True)
    trees = {}
    compile_cpp('staged_audit/branch.cpp', work / 'branch')
    raw_m = frozen['index']['chains']['raw_edges']
    for path in sorted(proofs.glob('lower*.proof.gz')):
        data = _read(path, digests)
        request, detail = inspect_tree(data, sites, lengths, raw_m)
        check = _run(work / 'branch', index, request)
        require(all(detail[k] == check[k] for k in ('claims', 'entries', 'leaves')),
                'partial branch check')
        b = data['budget']
        require(path.name == f'lower{b}.proof.gz', 'mislabelled branch')
        trees[path.name] = dict(budget=b, **detail, labels=check['labels'])
        lower[b] = max(lower[b], detail['lower'])
        print(path.name, detail['leaves'], detail['claims'], detail['lower'], flush=True)
    require(snapshot(index) == INDEX_SHA and all(snapshot(proofs / k) == v
                                                for k, v in digests.items()),
            'changed staged inputs')
    require({p.name for p in proofs.glob('*.gz')} == set(digests), 'unverified archive')
    return dict(bounds=endpoints(lower, upper), schedules=receipt, prices=weights,
                branches=trees, digests=digests, index=INDEX_SHA, raw_lower=lower, raw_upper=upper)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--cache', type=Path, default=CACHE)
    args = parser.parse_args()
    check_directory(args.out)
    args.out.mkdir(exist_ok=True, parents=True)
    paths = check_inputs(args.out, args.cache)
    data = verify(args.out, *paths)
    target = args.out / 'common.json'
    save_receipt(target, (json.dumps(data, indent=2, sort_keys=True) + '\n').encode())
    print('Certified intervals', data['bounds'], flush=True)


if __name__ == '__main__':
    main()
