"""Certify independent trip price minima and an integer bound on a shared list."""
import argparse
from collections import defaultdict
from itertools import chain, product
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from .bounds import cover, geometry
from .reference import CACHE, inputs, require, snapshot
from .verify import HERE, RANGES, _line, _pair, _read, _row, _run, parse, validate_index


def _rewards(tiers):
    """Cumulative charge when all positions to this depth are reported."""
    amount = 0
    yield 0, 0
    for size, payment in sorted(tiers):
        amount += payment
        yield size, amount


def penalties(lengths, arcs, weights, den, cap):
    """Bound every chain's excess revenue using exact interval prices.

    The greatest satisfied thresholds at the two ends determine all revenue.
    Covering their union costs no more than the actual reports. Thus checking
    those endpoint pairs bounds every list, including redundant reports.
    """
    grouped = {}
    for (a, q), value in weights.items():
        e, backward = arcs[a]
        if e not in grouped:
            grouped[e] = ([], [])
        grouped[e][backward].append((q, value))
    states, penalty, active = 0, 0, 0
    for e, (right, left) in grouped.items():
        n = len(lengths[e])
        worst = 0
        for (f, gain), (r, gain2) in product(_rewards(right), _rewards(left)):
            if f == r == 0:
                continue
            marks = {j for j in range(n) if j < r or j >= n-f}
            price = cover(lengths[e], marks, cap)
            worst = max(worst, gain+gain2-den*price)
            states += 1
        penalty += worst
        active += int(worst > 0)
    return dict(chains=len(grouped), penalized_chains=active, states=states, penalty=penalty)


def encode(proof, sites, lengths, arcs, cap):
    """Build reverse-search requests and reconstruct the global lower bound."""
    require(type(proof) is dict and set(proof) == {'den', 'claims'}, 'invalid proof fields')
    den, claims = proof['den'], proof['claims']
    require(type(den) is int and den > 0 and type(claims) is list, 'invalid proof')
    requests, weights = [], defaultdict(int)
    total, entries = 0, 0
    for row in claims:
        require(type(row) is list and len(row) == 4, 'invalid claim')
        s, t, cost, terms = row
        _pair(s, t, sites)
        require(type(cost) is int and cost >= 0 and type(terms) is list, 'invalid claimed price')
        seen = set()
        for term in terms:
            require(_row(term, 3), 'bad weight format')
            a, q, value = term
            require(0 <= a < len(arcs) and 1 <= q <= len(lengths[arcs[a][0]]) and value > 0
                    and (a, q) not in seen, 'invalid or duplicate weight')
            seen.add((a, q))
            weights[a, q] += value
        requests.append(_line('W', s, t, cost, len(terms), *chain.from_iterable(terms)))
        entries += len(terms)
        total += cost
    stats = penalties(lengths, arcs, weights, den, cap)
    numerator = total - stats['penalty']
    stats.update(den=den, claimed=total, entries=entries, claims=len(claims), numerator=numerator,
                 lower=-(-numerator//den))
    return ''.join(requests), stats


def verify(checker, index, sites, lengths, arcs, rule, proof):
    """Return a bound only after every stated trip minimum has been checked."""
    require(rule in RANGES and rule != 'none', 'invalid report rule')
    commands, stats = encode(proof, sites, lengths, arcs, RANGES[rule])
    actual = _run(checker, index, commands)
    require(actual['entries'] == stats['entries'] and actual['claims'] == stats['claims'],
            'incomplete minimum replay')
    return dict(stats, labels=actual['labels'])


def _sources():
    return {name: snapshot(HERE/name) for name in
            ('index.hpp', 'prices.cpp', 'prices.py', 'verify.py', 'bounds.py')}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--map', type=Path, required=True)
    parser.add_argument('--cache', type=Path, default=CACHE)
    parser.add_argument('--proof', action='append', nargs=2, required=True, metavar=('RULE', 'PATH'))
    parser.add_argument('--receipt', type=Path, required=True)
    args = parser.parse_args()
    info = validate_index(args.cache, inputs(args.map))
    index = args.cache/'index.txt'
    lengths, arcs = geometry(index)
    results = {}
    sources = _sources()
    with TemporaryDirectory() as directory:
        checker = Path(directory)/'prices'
        subprocess.run(['g++', '-std=c++17', '-O3', '-Wall', '-Wextra', '-Wpedantic',
                        HERE/'prices.cpp', '-o', checker], check=True)
        binary = snapshot(checker)
        for rule, name in args.proof:
            require(rule not in results, 'duplicate proof rule')
            raw, digest = _read(Path(name))
            outcome = verify(checker, index, info['sites'], lengths, arcs, rule, parse(raw))
            results[rule] = dict(outcome, digest=digest)
            print(rule, results[rule], flush=True)
    require(_sources() == sources and validate_index(args.cache, inputs(args.map)) == info,
            'changed pricing inputs')
    receipt = dict(index=info, runner=binary, sources=sources, proofs=results)
    args.receipt.write_text(json.dumps(receipt, sort_keys=True, indent=2)+'\n')


if __name__ == '__main__':
    main()
