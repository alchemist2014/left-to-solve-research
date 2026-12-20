"""Independently replay one or more full fixed lists and/or necessity clauses."""
import argparse
from fractions import Fraction
import gzip
from hashlib import sha256
from itertools import chain, permutations
import json
from math import fsum
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from .reference import CACHE, DATA, inputs, require, snapshot


HERE = Path(__file__).resolve().parent
RANGES = {'none': 0, 'individual': 0, '100m': 10000, '250m': 25000, '500m': 50000, 'full': -1}
INDEX_SHA = '1fc808e284b741ae62dfc202b0e0cf71ff253d568758be806d3d4716bf4be8f9'


# Fingerprint the descriptive fields as well as the exact search index.
METADATA_SHA = '74d3d1ae20fd2e8625785171cc2071ef13324827275df4b8ce92f70aa9af6437'


def parse(raw):
    """Reject silent key replacement and non-JSON numeric constants."""
    def object_pairs(items):
        obj = dict(items)
        require(len(obj) == len(items), 'duplicate key')
        return obj

    def invalid_number(value):
        raise ValueError('invalid number ' + value)

    return json.loads(raw, object_pairs_hook=object_pairs, parse_constant=invalid_number)


def validate_index(directory, fixed):
    info = parse((directory/'index.json').read_bytes())
    require(type(info) is dict and info.get('inputs') == fixed, 'changed replacement-path inputs')
    descriptive = {k: v for k, v in info.items() if k != 'inputs'}
    canonical = json.dumps(descriptive, sort_keys=True, separators=(',', ':')).encode('ascii')
    require(sha256(canonical).hexdigest() == METADATA_SHA, 'changed index metadata')
    require(info['index'] == INDEX_SHA == snapshot(directory/'index.txt'), 'bad index hash')
    sites = sorted(map(int, parse((DATA/'raw.json').read_bytes())['sites']))
    require(info['sites'] == sites and len(sites) == 61 and info['pairs'] == 3660,
            'site order or panel changed')
    require(info['exported'] == fixed['exported'], 'changed exported graph')
    return info


def _row(values, n):
    return type(values) is list and len(values) == n and all(type(x) is int for x in values)


def _pair(s, t, sites):
    require(type(s) is int and type(t) is int and s != t and s in sites and t in sites,
            'invalid ordered trip')


def _line(*fields):
    return ' '.join(map(str, fields)) + '\n'


def encode_clause(row, sites):
    """Convert one ordered-pair disjunction to an independent replay request."""
    require(type(row) is list and len(row) == 3, 'invalid clause')
    s, t, terms = row
    _pair(s, t, sites)
    require(type(terms) is list and terms, 'empty clause')
    used = set()
    for term in terms:
        require(_row(term, 2) and term[0] >= 0 and term[1] > 0 and term[0] not in used,
                'invalid or duplicate literal')
        used.add(term[0])
    return _line('C', s, t, len(terms), *chain.from_iterable(terms))


def _metrics(rows):
    valid = [(d, w) for _, _, d, w, _ in rows if w >= 0]
    n = len(valid)
    result = dict(connected=len(rows), guaranteed=n, shortest=sum(d == w for d, w in valid))
    if n:
        ratios = sorted(Fraction(w, d) for d, w in valid)
        extra = sorted(w-d for d, w in valid)
        k = (95*n+99)//100-1
        result.update(sum_direct_cm=sum(d for d, _ in valid), sum_clear_cm=sum(w for _, w in valid),
                      mean_ratio=fsum(ratios)/n, p95_ratio=float(ratios[k]), max_ratio=float(ratios[-1]),
                      mean_extra_km=sum(extra)/(100000*n), p95_extra_km=extra[k]/100000,
                      max_extra_km=extra[-1]/100000)
    return result


def encode_plan(plan, sites, rule):
    """Require exactly one fixed-list witness for each ordered pair."""
    require(rule in RANGES, 'unknown rule')
    require(type(plan) is dict and set(plan) == {'reports', 'trips'}, 'bad plan fields')
    reports, trips = plan['reports'], plan['trips']
    require(type(reports) is list and type(trips) is list, 'bad plan format')
    require(rule != 'none' or not reports, 'zero baseline has reports')
    for row in reports:
        require(_row(row, 3) and min(row[:2]) >= 0 and row[2] > 0, 'invalid report')
    require(len(set(map(tuple, reports))) == len(reports), 'duplicate report')
    commands = [_line('P', RANGES[rule], len(reports), *chain.from_iterable(reports))]
    expected = set(permutations(sites, 2))
    for row in trips:
        require(type(row) is list and len(row) == 5 and _row(row[:4], 4), 'bad trip row')
        s, t, direct, length, path = row
        _pair(s, t, sites)
        require((s, t) in expected and direct > 0, 'repeated pair or invalid distance')
        expected.remove((s, t))
        require(type(path) is list and all(type(e) is int and e >= 0 for e in path), 'bad path')
        require((length == -1 and not path and rule == 'none') or
                (direct <= length <= 2*direct and path), 'missing witness or invalid clear cost')
        commands.append(_line('F', s, t, direct, length, len(path), *path))
    require(not expected, 'incomplete trip panel')
    return ''.join(commands), _metrics(trips)


def _run(checker, index, commands):
    result = subprocess.run([checker, index], input=commands, text=True, capture_output=True)
    require(result.returncode == 0, 'independent replay failed ' + result.stderr.strip())
    return parse(result.stdout)


def _read(path):
    raw = path.read_bytes()
    measured = sha256(raw).hexdigest()
    if raw.startswith(b'\x1f\x8b'):
        raw = gzip.decompress(raw)
    return raw, measured


def clauses(checker, index, path, sites):
    raw, digest = _read(path)
    records = [parse(line) for line in raw.splitlines()]
    require(records, 'empty clause archive')
    commands = ''.join(encode_clause(row, sites) for row in records)
    counts = _run(checker, index, commands)
    require(counts['clauses'] == len(records) and counts['literals'] == sum(len(r[2]) for r in records),
            'incomplete clause replay')
    return dict(digest=digest, counts=counts)


def panel(checker, index, path, sites, rule):
    raw, digest = _read(path)
    plan = parse(raw)
    commands, metrics = encode_plan(plan, sites, rule)
    counts = _run(checker, index, commands)
    require(counts['plans'] == 1 and counts['reports'] == len(plan['reports'])
            and counts['trips'] == metrics['connected']
            and counts['failed'] == metrics['connected']-metrics['guaranteed'],
            'incomplete panel replay')
    return dict(rule=rule, digest=digest, counts=counts, metrics=metrics)


def _verify(args, checker, reference):
    index, sites = args.cache/'index.txt', reference['sites']
    result = {'index': reference, 'runner': snapshot(checker), 'panels': {}}
    if args.clauses:
        result['clauses'] = clauses(checker, index, args.clauses, sites)
        print('clauses', result['clauses']['counts'], flush=True)
    for label, rule, path in args.plan:
        require(label and label not in result['panels'], 'duplicate plan label')
        item = panel(checker, index, Path(path), sites, rule)
        print(label, item['counts'], item['metrics'], flush=True)
        result['panels'][label] = item
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--map', type=Path, required=True)
    parser.add_argument('--cache', type=Path, default=CACHE)
    parser.add_argument('--clauses', type=Path)
    parser.add_argument('--plan', action='append', nargs=3, default=[], metavar=('LABEL', 'RULE', 'PATH'))
    parser.add_argument('--receipt', type=Path, required=True)
    args = parser.parse_args()
    require(args.clauses or args.plan, 'no replay requests')
    fixed = inputs(args.map)
    info = validate_index(args.cache, fixed)
    def source_digests():
        return {f: snapshot(HERE/f) for f in ('index.hpp', 'replay.cpp', 'verify.py')}

    sources = source_digests()
    with TemporaryDirectory() as directory:
        checker = Path(directory)/'replay'
        subprocess.run(['g++', '-std=c++17', '-O3', '-Wall', '-Wextra', '-Wpedantic',
                        HERE/'replay.cpp', '-o', checker], check=True)
        result = _verify(args, checker, info)
    require(source_digests() == sources and validate_index(args.cache, inputs(args.map)) == info,
            'replay inputs changed')
    result['sources'] = sources
    args.receipt.write_text(json.dumps(result, sort_keys=True, indent=2) + '\n')


if __name__ == '__main__':
    main()
