"""Independent forward and reverse replays of all positive gains."""
from concurrent.futures import ThreadPoolExecutor
import argparse
import gzip
import hashlib
from itertools import accumulate
import json
from pathlib import Path
import time
import subprocess

from experiments.shared_audit.reference import require
from experiments.shared_audit.verify import parse
from experiments.staged.upgrades import annotated, offers
from experiments.staged_audit.replay import check_directory, check_inputs, compile_cpp, save_receipt
from experiments.shared_audit.bounds import geometry
from experiments.shared_audit.reference import CACHE, snapshot
from experiments.shared_audit.verify import INDEX_SHA
from experiments.staged.catalog import catalog, selected, HERE
from experiments.staged.upgrades import after, count, physical, pick, validate


def programs(work):
    paths = work / 'upgrade_forward', work / 'upgrade_reverse'
    for folder, path in zip(('staged','staged_audit'), paths, strict=True):
        compile_cpp(folder+'/upgrades.cpp', path)
    return paths


def compare(forward, backward, trips, both):
    data = []
    for a, b, pair in zip(forward, backward, trips, strict=True):
        row, reverse = parse(a), parse(b)
        first, second = annotated(row)
        require(type(reverse) is list and len(reverse) == 5 and
                all(type(x) is int for x in reverse[:3]) and row[:3] == reverse[:3] and
                tuple(row[:2]) == tuple(pair), 'changed request or cost')
        require(offers(reverse[3],1) == first and offers(reverse[4],2) == second and
                (both or not second), 'different gain for at least one offer')
        data.append(row)
    require(data, 'empty upgrade panel')
    return data


def execute(binaries, index, span, paid, trips, both):
    text = (f'{span} {len(paid)}\n' + ''.join(f'{e} {i} {n}\n' for e,i,n in paid)
            + ''.join(f'{s} {t}\n' for s,t in trips))

    def run(binary):
        args = [binary, index] + ([] if both else ['single'])
        p = subprocess.run(args, input=text.encode('ascii'), capture_output=True)
        require(p.returncode == 0, f'{binary.name} failed {p.stderr!r}')
        return p.stdout.splitlines()
    with ThreadPoolExecutor(max_workers=2) as jobs:
        left, right = jobs.map(run, binaries)
    return compare(left, right, trips, both)

def check_allowances(records, curves):
    """A trip can spend either allowance entirely on itself in isolation."""
    for row, curve in zip(records, curves, strict=True):
        one, two = annotated(row)
        x = max(one.values(), default=0)
        y = max([x, *two.values()])
        for k, saved in ((1, x), (2, y)):
            require(row[2]-saved == min(w for q,w in curve if q <= k),
                    'private allowance and common gain disagree')


def pair_ties(get, first, target, report, p, cap):
    """Recover all physical winners when one strict canonical pair wins.

    On distinct chains any winning physical choices extend to that pair.
    Holding its second report fixed tests every possible first report.
    Then hold each surviving first choice fixed and test the second chain.
    """
    a, b = report['leading'][0]['reports']
    require(a[0] != b[0] and report['optimal_pair_count'] == 1,
            'expected a unique strict optimum on distinct chains')
    before = sum(row[2] for row in first)
    optimum = before-report['overall']
    tied = []
    held = get([b], after(first,b))
    candidates = physical(held,p,cap)
    require(candidates['before'] - candidates['saved'] == optimum,
            'fixing second report changes optimal gain')
    for x in candidates['physical_ties']:
        require(x[0] == a[0], 'unexpected first chain')
        data = get([x], after(first,x))
        other = physical(data,p,cap)
        require(other['before'] - other['saved'] == optimum, 'first report changed optimum')
        for y in other['physical_ties']:
            require(y[0] == b[0], 'unexpected second chain')
            prices = after(data,y)
            require(sum(prices) == optimum, 'joint physical gain changed')
            if (x,y) == (a,b):
                require(prices == target, 'changed per-trip pair savings')
            tied.append((x,y))
    require((a,b) in tied, 'canonical optimum absent')
    return sorted(tied)


class Archive:
    """Collect raw integer ledgers or read the exact ledgers back for re-scoring."""

    def __init__(self, folder, cache=None):
        self.full = cache is not None
        self.folder = folder
        self.files = {}
        self.scores = {}
        if self.full:
            check_directory(folder)
            self.folder.mkdir(parents=True, exist_ok=True)
            self.index = check_inputs(folder.parent, cache)[0]
            self.bins = programs(folder.parent)
        widths = self.entry('widths', lambda: geometry(self.index)[0])
        require(len(widths) == 94259 and sum(map(len,widths)) == 572680 and
                all(type(w) is int and w > 0 for row in widths for w in row), 'bad widths')
        self.p = [list(accumulate(row,initial=0)) for row in widths]

    def entry(self, key, compute):
        path = self.folder / (key+'.json.gz')
        if self.full:
            data = compute()
            raw = (json.dumps(data,separators=(',',':'))+'\n').encode()
            save_receipt(path, gzip.compress(raw, mtime=0))
        else:
            raw = gzip.decompress(path.read_bytes())
            data = parse(raw)
        self.files[key] = hashlib.sha256(raw).hexdigest()
        return data

    def rule(self, label):
        cap, initial, _ = selected(label)
        _, (trips, direct, curves) = catalog(label)
        before = [c[0][1] for c in curves]
        limit = 25 if label == '250m' else 1
        calls = 0
        start = time.monotonic()
        ledgers = {}

        def get(extra, prices, both=False):
            nonlocal calls
            plan = tuple(sorted(tuple(r) for r in extra))
            if (plan,both) not in ledgers:
                key = f'{label}-{calls:02d}'
                calls += 1

                def run():
                    return execute(self.bins,self.index,cap,[*initial,*plan],trips,both)
                saved = self.entry(key,run)
                if not both:
                    require(all(len(r) == 5 and not r[4] for r in saved), 'unexpected joint ledger')
                ledgers[plan,both] = (key,saved)
                print(key, len(plan), round(time.monotonic()-start, 2), 'seconds', flush=True)
            key, ledger = ledgers[plan,both]
            validate(ledger,trips,prices,direct,self.p,cap)
            self.scores[key] = dict(extras=plan, pairs=both, before=sum(prices))
            return ledger

        first = get([],before,True)
        check_allowances(first,curves)
        score, target = pick(first)
        score['physical_ties'] = pair_ties(get,first,target,score,self.p,cap)
        # Replay the joint winner with no further allowance.
        get(score['leading'][0]['reports'],target)

        current = first
        steps, additions = [], []
        for k in range(limit):
            result = physical(current, self.p, cap)
            chosen = result['winner']
            require(chosen and result['saved'] > 0, 'no improvement')
            steps.append(result)
            additions.append(chosen)
            # Recompute the entire list, including the very last purchase.
            current = get(additions,after(current,chosen))
        final = sum(row[2] for row in current)
        require(sum(before)-final == sum(step['saved'] for step in steps),
                'accumulated gain mismatch')
        return dict(steps=steps, joint=score, legal=sum(count(p,cap) for p in self.p),
                    before=sum(before), final=final, direct=sum(direct))

    def replay(self):
        rules = {name:self.rule(name) for name in ('250m','individual','100m','500m','full')}
        if self.full:
            require(snapshot(self.index) == INDEX_SHA, 'changed index')
        require({p.name for p in self.folder.iterdir()} == {k+'.json.gz' for k in self.files},
                'unexpected files in score archive')
        return dict(rules=rules, sha256=self.files, calls=self.scores, index=INDEX_SHA)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache', type=Path, default=CACHE)
    parser.add_argument('--out', type=Path, help='full recomputation in a scratch directory')
    parser.add_argument('--rescore', type=Path, help='use ledgers from this results folder')
    args = parser.parse_args()
    require(args.out is None or args.rescore is None, 'choose one replay mode')
    if args.out is not None:
        check_directory(args.out)
        dest = args.out
        audit = Archive(dest / 'upgrades', args.cache)
    else:
        dest = args.rescore or HERE
        audit = Archive(dest / 'upgrades')
    result = audit.replay()
    data = (json.dumps(result,sort_keys=True,indent=2)+'\n').encode()
    name = 'upgrades.json'
    if args.out:
        save_receipt(args.out/name, data)
    else:
        require((dest/name).read_bytes() == data, 'changed score receipt')
    if (HERE/name).is_file():
        require((HERE/name).read_bytes() == data, 'replay differs from archive')
    print('Recomputed both searches.' if args.out else 'Re-scored the archived ledgers only.')
    print({k:(v['steps'][0]['saved'],v['joint']['pair']) for k,v in result['rules'].items()})


if __name__ == '__main__':
    main()
