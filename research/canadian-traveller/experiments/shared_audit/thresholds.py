"""Verify complete binary branches on directed suffix coverage with sparse prices."""
import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from .bounds import geometry
from .prices import encode, _sources
from .reference import CACHE, inputs, require, snapshot
from .verify import HERE, RANGES, _read, _run, parse, validate_index


@lru_cache(maxsize=40000)
def _prefix(lengths, cap):
    """Prices of the empty prefix and every nonempty prefix of this chain."""
    prices = [0]
    for j, length in enumerate(lengths):
        best = prices[-1]+1
        for i in range(j-1, -1, -1):
            length += lengths[i]
            if cap != -1 and length > cap:
                break
            best = min(best, 1+prices[i])
        prices.append(best)
    return tuple(prices)


def _side(terms, direction, low, high, prices, den):
    levels = {low}
    gains = defaultdict(int)
    for side, amount, weight in terms:
        if side == direction:
            gains[amount] += weight
            if low <= amount <= high:
                levels.add(amount)
    for depth in levels:
        revenue = sum(w for k, w in gains.items() if k <= depth)
        yield depth, revenue - den*prices[depth]


def chain_maximum(lengths, terms, den, cap, low, high):
    """Exact maximum of revenue minus scaled cost on one conditioned chain.

    Pair order is forward suffix, reverse suffix. Incomplete coverage requires
    a gap, so no purchased interval can join the two marked ends. Each end can
    be shortened to its last charged level or its lower bound. Full coverage
    has both depths equal to n and is priced separately.
    """
    if any(l > h for l, h in zip(low, high, strict=True)):
        return None
    cm = tuple(lengths)
    n = len(cm)
    prefix, suffix = _prefix(cm, cap), _prefix(cm[::-1], cap)
    forward = _side(terms, 0, low[0], high[0], suffix, den)
    reverse = _side(terms, 1, low[1], high[1], prefix, den)
    values = [a+b for (f, a), (r, b) in product(forward, reverse) if f+r < n]
    if min(high) >= n:
        values.append(sum(w for _, _, w in terms) - den*prefix[n])
    return max(values, default=None)


def _valid(lengths, arcs, a, q):
    require(type(a) is int and type(q) is int and 0 <= a < len(arcs)
            and 1 <= q <= len(lengths[arcs[a][0]]), 'bad split threshold')


class _Support:
    def __init__(self, lengths, arcs, weights, den, cap):
        self.lengths, self.arcs, self.den, self.cap = lengths, arcs, den, cap
        self.terms = defaultdict(list)
        for (a, q), value in weights.items():
            e, side = arcs[a]
            self.terms[e].append((side, q, value))
        self.full = {}
        for e, terms in self.terms.items():
            cm = lengths[e]
            self.full[e] = chain_maximum(cm, terms, den, cap, (0, 0), (len(cm),)*2)
        self.unconditional = sum(self.full.values())

    def restrict(self, path):
        bounds = {}
        for a, q, paid in path:
            _valid(self.lengths, self.arcs, a, q)
            require(type(paid) is bool, 'bad decision')
            e, side = self.arcs[a]
            low, high = bounds.setdefault(e, ([0, 0], [len(self.lengths[e])]*2))
            if paid:
                low[side] = max(low[side], q)
            else:
                high[side] = min(high[side], q-1)
        result = self.unconditional
        for e, (low, high) in bounds.items():
            allowed = chain_maximum(self.lengths[e], self.terms.get(e, ()),
                                    self.den, self.cap, low, high)
            if allowed is None:
                return None
            # A required chain can have a negative maximum. Its empty state
            # is then forbidden. This also applies to chains with no tolls.
            result += allowed - self.full.get(e, 0)
        return result


def restricted_penalty(lengths, arcs, weights, den, cap, path):
    """Sum signed maxima over chains, or return None for an impossible box."""
    return _Support(lengths, arcs, weights, den, cap).restrict(path)


class _Audit:
    def __init__(self, sites, lengths, arcs, cap):
        self.sites, self.lengths, self.arcs, self.cap = sites, lengths, arcs, cap
        self.requests = []
        self.profiles = []
        self.details = []
        self.totals = dict(claims=0, entries=0, splits=0, leaves=0, impossible=0, depth=0)

    def add(self, proof):
        request, stats = encode(proof, self.sites, self.lengths, self.arcs, self.cap)
        self.requests.append(request)
        weights = defaultdict(int)
        for _, _, _, tolls in proof['claims']:
            for a, q, w in tolls:
                weights[a, q] += w
        support = _Support(self.lengths, self.arcs, weights, stats['den'], self.cap)
        require(stats['penalty'] == support.unconditional, 'unconditioned penalty mismatch')
        self.totals['claims'] += stats['claims']
        self.totals['entries'] += stats['entries']
        self.profiles.append((stats['claimed'], stats['den'], support))
        return len(self.profiles)-1

    def leaf(self, node, path, saved):
        self.totals['leaves'] += 1
        if node == ['empty']:
            require(restricted_penalty(self.lengths, self.arcs, {}, 1, self.cap, path) is None,
                    'nonempty branch incorrectly pruned')
            self.totals['impossible'] += 1
            return
        if type(node) is dict:
            i = self.add(node)
        else:
            require(type(node) is list and len(node) == 2 and node[0] == 'use'
                    and type(node[1]) is int and 0 <= node[1] < saved, 'bad profile reference')
            i = node[1]
        total, den, support = self.profiles[i]
        penalty = support.restrict(path)
        if penalty is None:
            self.totals['impossible'] += 1
            return
        value = total - penalty
        self.details.append(dict(leaf=self.totals['leaves'], proof=i, penalty=penalty,
                                 numerator=value, den=den, lower=-(-value//den)))

    def check(self, doc):
        if type(doc) is dict and 'tree' in doc:
            require(set(doc) == {'tree', 'proofs'} and type(doc['proofs']) is list,
                    'bad proof wrapper')
            for proof in doc['proofs']:
                self.add(proof)
            doc = doc['tree']
        saved = len(self.profiles)
        stack = [(doc, ())]
        while stack:
            node, path = stack.pop()
            self.totals['depth'] = max(self.totals['depth'], len(path))
            if type(node) is list and node and node[0] == 'split':
                require(len(node) == 5, 'split must have two children')
                _, a, q, deficient, paid = node
                _valid(self.lengths, self.arcs, a, q)
                self.totals['splits'] += 1
                stack.append((paid, path+((a, q, True),)))
                stack.append((deficient, path+((a, q, False),)))
            else:
                self.leaf(node, path, saved)
        require(self.details and self.totals['leaves'] == self.totals['splits']+1,
                'incomplete proof tree')
        self.totals.update(profiles=len(self.profiles), details=self.details,
                           lower=min(leaf['lower'] for leaf in self.details))
        return ''.join(self.requests), self.totals


def analyze(doc, sites, lengths, arcs, cap):
    """Check the tree arithmetic and prepare requests for all trip minima."""
    return _Audit(sites, lengths, arcs, cap).check(doc)


def verify(checker, index, sites, lengths, arcs, rule, doc):
    """Validate all minima once per profile and return the weakest live leaf."""
    require(rule in RANGES and rule != 'none', 'invalid rule')
    commands, stats = analyze(doc, sites, lengths, arcs, RANGES[rule])
    observed = _run(checker, index, commands)
    require(observed['claims'] == stats['claims'] and observed['entries'] == stats['entries'],
            'incomplete branch replay')
    return dict(stats, labels=observed['labels'])


def _digests():
    return {**_sources(), 'thresholds.py': snapshot(Path(__file__))}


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
    sources = _digests()
    with TemporaryDirectory() as directory:
        checker = Path(directory)/'prices'
        subprocess.run(['g++', '-std=c++17', '-O3', '-Wall', '-Wextra', '-Wpedantic',
                        HERE/'prices.cpp', '-o', checker], check=True)
        binary = snapshot(checker)
        for rule, name in args.proof:
            require(rule not in results, 'duplicate rule')
            raw, digest = _read(Path(name))
            outcome = verify(checker, index, info['sites'], lengths, arcs, rule, parse(raw))
            results[rule] = dict(outcome, digest=digest)
            print(rule, {k: v for k, v in outcome.items() if k != 'details'}, flush=True)
    require(_digests() == sources and validate_index(args.cache, inputs(args.map)) == info,
            'changed pricing inputs')
    receipt = dict(index=info, runner=binary, sources=sources, proofs=results)
    args.receipt.write_text(json.dumps(receipt, sort_keys=True, indent=2)+'\n')


if __name__ == '__main__':
    main()
