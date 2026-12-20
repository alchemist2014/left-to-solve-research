"""Check separate purchases and fixed-path unions from the pinned prior archives."""
import argparse
from collections import defaultdict
import gzip
from hashlib import sha256
from itertools import permutations
import json
from pathlib import Path

from .bounds import cover
from .reference import CACHE, DATA, inputs, require, snapshot
from .verify import RANGES, _metrics, _read, parse, validate_index


SOURCES = {
    'budgets-original': '3d36e4f244884db13f5172acf5f42b5c270e1570440ddc6f20118eb994ce2cd3',
    'intervals': '4e468b707e7a90ec26429c5a1f1fffe5232dce4cb5d0e92e99e380427053e256',
}
RULE = {v: k for k, v in RANGES.items() if k != 'none'}


def required(steps, reverse, elapsed, optimum, recovery, mandatory=False):
    """List each late raw tail as (stored index, ID, cm) in traversal order."""
    late, offset, returning = [], 0, True
    positions = range(len(steps)-1, -1, -1) if reverse else range(len(steps))
    for j in positions:
        q, cm, permission = steps[j]
        require(permission & (2 if reverse else 1), 'forbidden direction')
        if not mandatory and (not returning or recovery < 0 or
                              elapsed + offset + offset + recovery > 2*optimum):
            late.append((j, q, cm))
        returning = returning and permission == 3
        offset += cm
    return late


def split(steps, cap):
    """Minimize the number of intervals, preferring a longer first one at ties."""
    n = len(steps)
    prices, successor = [0]*(n+1), [None]*n
    for i in range(n-1, -1, -1):
        length = 0
        prices[i] = n+1
        for j in range(i, n):
            length += steps[j][2]
            if cap != -1 and length > cap and i < j:
                break
            if prices[i] >= prices[j+1]+1:
                prices[i], successor[i] = prices[j+1]+1, j+1
    result, i = [], 0
    while i < n:
        result.append(steps[i:successor[i]])
        i = successor[i]
    return result


def verify_cover(geometry, marks, plan, cap):
    """Validate the reported regrouping against a full interval DP per chain."""
    covered = defaultdict(set)
    for e, k, n in plan:
        require(0 <= e < len(geometry) and k >= 0 and n > 0, 'invalid report')
        steps = geometry[e][2]
        require(k+n <= len(steps) and
                (n == 1 or cap < 0 or sum(cm for _, cm, _ in steps[k:k+n]) <= cap),
                'illegal interval')
        covered[e].update(range(k, k+n))
    minimum = 0
    for e, required_ids in marks.items():
        require(required_ids <= covered[e], 'missing fixed-path positions')
        minimum += cover([cm for _, cm, _ in geometry[e][2]], required_ids, cap)
    require(minimum == len(plan), 'nonminimal regrouping')


def _archive():
    pinned = {}
    for folder, digest in SOURCES.items():
        raw = (DATA/folder/'manifest.json').read_bytes()
        require(sha256(raw).hexdigest() == digest, 'changed prior manifest')
        pinned[folder] = parse(raw)['targets']
    return pinned


def _rows(files, t):
    for folder, info in files.items():
        blob = (DATA/folder/f'{t}.jsonl.gz').read_bytes()
        require(sha256(blob).hexdigest() == info[str(t)]['digest'], 'changed prior archive')
        for line in gzip.decompress(blob).splitlines():
            row = parse(line)
            require(row['t'] == t, 'wrong destination record')
            cap = 0 if folder == 'budgets-original' else row['cap']
            yield row['s'], -1 if cap is None else cap, row['opt'], row['plans'][0]


def _roads(reference):
    n, m, count, _ = map(int, next(reference).split())
    sites = dict(tuple(map(int, next(reference).split())) for _ in range(count))
    roads = []
    for _ in range(m):
        u, v, _, *raw = map(int, next(reference).split())
        roads.append((u, v, list(zip(raw[::3], raw[1::3], raw[2::3], strict=True))))
    for _ in sites:
        next(reference)
    return n, sites, roads


def _target(reference, n, sites, t):
    require(int(next(reference)) == t, 'index order mismatch')
    distances = [tuple(map(int, next(reference).split())) for _ in range(n)]
    changes = {}
    for _ in range(len(sites)-1):
        s, _, *values = map(int, next(reference).split())
        changes[s] = dict(zip(values[::2], values[1::2], strict=True))
    return distances, changes


def _path(roads, distances, changes, s, t, path):
    direct = distances[s][0]
    elapsed, x, late = 0, s, []
    seen = {s}
    for e in path:
        u, v, positions = roads[e]
        require(x in (u, v), 'path jump')
        clear, first, gap = distances[x]
        loss = changes.get(e, 0)
        recovery = clear if first != e else (-1 if gap < 0 else clear+gap)
        need = required(positions, x == v, elapsed, direct+loss, recovery, loss == -1)
        if need:
            late.append((e, need))
        elapsed += sum(length for _, length, _ in positions)
        x = v if x == u else u
        require(x not in seen, 'cycle')
        seen.add(x)
    require(x == t and direct <= elapsed <= 2*direct, 'wrong endpoint or cap')
    return direct, elapsed, late


class _Totals:
    def __init__(self, cap):
        self.cap, self.total = cap, 0
        self.marks, self.trips, self.reports = defaultdict(set), {}, set()

    def record(self, s, t, d, plan, actual):
        direct, length, late = actual
        require((s, t) not in self.trips and d == direct and length == plan['length'],
                'incorrect or duplicate trip')
        self.trips[s, t] = (s, t, d, length, None)
        ordered = []
        for e, steps in late:
            self.marks[e].update(i for i, _, _ in steps)
            for part in split(steps, self.cap):
                ordered.append(','.join(str(q) for _, q, _ in part))
                self.reports.add((e, min(i for i, _, _ in part), len(part)))
        require(len(ordered) == plan['checks'] and
                sha256(' '.join(ordered).encode('ascii')).hexdigest() == plan['digest'],
                'prior report digest or price differs')
        self.total += len(ordered)

    def verify(self, prior, roads, sites):
        require(set(self.trips) == set(permutations(sites, 2)), 'incomplete purchase baseline')
        require(prior['total'] == self.total and prior['dedup'] == list(map(list, sorted(self.reports))),
                'wrong prior totals or deduplicated reports')
        verify_cover(roads, self.marks, prior['regroup'], self.cap)
        measurement = _metrics(self.trips.values())
        summary = prior['independent']
        require(summary['feasible'] == len(self.trips) and summary['infeasible'] == 0,
                'wrong independent denominator')
        for field in ('shortest', 'mean_ratio', 'p95_ratio', 'max_ratio', 'mean_extra_km'):
            require(measurement[field] == summary[field], 'changed independent measurement')
        return dict(total=self.total, dedup=len(self.reports), regroup=len(prior['regroup']),
                    positions=sum(map(len, self.marks.values())), metrics=measurement)


def recount(cache, previous):
    """Reconstruct prior reports and check both union comparisons."""
    files = _archive()
    groups = {cap: _Totals(cap) for cap in RULE}
    with (cache/'index.txt').open('r', encoding='ascii') as reference:
        n, sites, roads = _roads(reference)
        for t in sites:
            distances, changes = _target(reference, n, sites, t)
            paths = {}
            for s, cap, d, plan in _rows(files, t):
                key = s, tuple(plan['path'])
                if key not in paths:
                    paths[key] = _path(roads, distances, changes[s], sites[s], sites[t], key[1])
                groups[cap].record(s, t, d, plan, paths[key])
    require(set(previous) == set(RULE.values()), 'incomplete baseline')
    return {name: groups[cap].verify(previous[name], roads, sites) for cap, name in RULE.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--map', type=Path, required=True)
    parser.add_argument('--cache', type=Path, default=CACHE)
    parser.add_argument('--baseline', type=Path, required=True)
    parser.add_argument('--receipt', type=Path, required=True)
    args = parser.parse_args()
    index = validate_index(args.cache, inputs(args.map))
    raw, digest = _read(args.baseline)
    prices = recount(args.cache, parse(raw))
    require(validate_index(args.cache, inputs(args.map)) == index, 'changed index')
    sources = {name: snapshot(Path(__file__).with_name(name))
               for name in ('recount.py', 'bounds.py', 'verify.py')}
    result = dict(sources=sources, manifests=SOURCES, baseline=digest,
                  index=index['index'], prices=prices)
    args.receipt.write_text(json.dumps(result, sort_keys=True, indent=2)+'\n')
    print(json.dumps(prices))


if __name__ == '__main__':
    main()
