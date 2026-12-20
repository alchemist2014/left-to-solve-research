"""How many trips would become longer when the allocation objective changes?"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
import gzip
from itertools import groupby
import json
from math import comb
from pathlib import Path

from experiments.shared_audit.reference import require
from experiments.shared_audit.verify import parse
from experiments.staged.catalog import HERE, catalog
from experiments.staged.panel import check_record, compare_file, metrics
from experiments.staged.pool import optimize, restrict, validate
from experiments.staged_audit.allocations import check_allocation, ties


def prices(curves, plan):
    result = []
    for row,q in zip(curves,plan,strict=True):
        table = dict(row)
        require(type(q) is int and q in table, 'off-curve allowance')
        result.append(table[q])
    return result


def exchanges(curves, proof, count):
    """Certify a product of exchange classes using an independent optimum count.

    The particular study instances need only binary choices after filtering.
    Reject any other case, including when these classes fail to exhaust the ties.
    """
    p,t = proof['rate']
    options = defaultdict(list)
    for i,(row,q) in enumerate(zip(curves, proof['choices'], strict=True)):
        value = min(p*j + t*d for j,d in row)
        valid = [(j,d) for j,d in row if p*j+t*d <= value + proof['gap']]
        require(len(valid) in (1,2) and q in dict(valid), 'require one or two choices')
        if len(valid) == 2:
            (a,w),(b,z) = valid
            options[b-a,w-z].append((i,a,q==b))
    amount, classes = 1, []
    for (checks,saved), group in sorted(options.items()):
        h = sum(high for _,_,high in group)
        if 0 < h < len(group):
            ids,low,_ = zip(*group)
            amount *= comb(len(group),h)
            classes.append(dict(ids=list(ids), low=list(low), higher=h, checks=checks, saved=saved))
    require(type(count) is int and amount == count, 'exchange families incomplete')
    return classes


def envelope(curves, plan, classes):
    """The best price attained separately for each trip among the ties."""
    result = list(plan)
    for item in classes:
        for i,q in zip(item['ids'],item['low'],strict=True):
            result[i] = q + item['checks']
    prices(curves,result)
    return result


def invariant(curves, plan, fixed, classes):
    """Test invariance of the joint change histogram as the first plan varies."""
    for item in classes:
        options = set()
        for i,q in zip(item['ids'],item['low'],strict=True):
            v = fixed[i]
            row = dict(curves[i])
            require(plan[i] in (q,q+item['checks']), 'broken exchange')
            options.add((q-v,row[q]-row[v]))
        if len(options) > 1:
            return False
    return True


def contrast(curves, first, second):
    # Positive differences are longer journeys under the second allocation.
    old, new = prices(curves,first), prices(curves,second)
    changes = [b-a for a,b in zip(old,new,strict=True)]
    bought = [b-a for a,b in zip(first,second,strict=True)]
    return dict(longer=sum(x>0 for x in changes), shorter=sum(x<0 for x in changes),
                same=changes.count(0), longest_increase_cm=max([0,*changes]),
                largest_reduction_cm=-min([0,*changes]),
                added_cm=sum(x for x in changes if x>0),
                saved_cm=-sum(x for x in changes if x<0),
                added_checks=sum(q for q in bought if q>0),
                released_checks=-sum(q for q in bought if q<0))


def restriction(curves, direct, reference, roof, tolerance):
    before = prices(curves, reference)
    require(type(tolerance) is int and tolerance >= 0 and all(d>0 for d in direct),
            'invalid tolerance or direct length')
    choices = restrict(curves,direct,roof)
    kept = [[(q,w) for q,w in row if w <= d+tolerance]
            for row,d in zip(choices,before,strict=True)]
    require(all(kept), 'joint limits impossible')
    return kept


def release(curves, direct, reference, roof, tolerance, budget):
    """Minimize the number of longer trips, subject to both distance limits."""
    validate(curves,budget)
    safe = restriction(curves,direct,reference,roof,0)
    loose = restriction(curves,direct,reference,roof,tolerance)
    plan = [row[0][0] for row in safe]
    lower = [row[0][0] for row in loose]
    left = sum(plan) - budget
    order = sorted(range(len(curves)),key=lambda i: (lower[i]-plan[i],i))
    num = 0
    for i in order:
        if left <= 0 or lower[i] == plan[i]:
            break
        left -= plan[i]-lower[i]
        plan[i] = lower[i]
        num += 1
    return dict(minimum_budget=sum(lower), changes=None if left>0 else num,
                plan=None if left>0 else plan)


def _needed(hist, deficit):
    if deficit <= 0:
        return 0
    changed = 0
    for amount,n in sorted(hist.items(),reverse=True):
        if amount == 0:
            break
        if n*amount >= deficit:
            return changed + (deficit+amount-1)//amount
        deficit -= n*amount
        changed += n
    return None


def frontier(curves, direct, reference, roof, budget):
    """Minimum number of longer trips as a function of maximum increase."""
    validate(curves,budget)
    safe = restriction(curves,direct,reference,roof,0)
    baseline = prices(curves,reference)
    minimum = [row[0][0] for row in safe]
    deficit = sum(minimum)-budget
    if deficit <= 0:
        return [[0,0]]
    events = []
    for i,row in enumerate(restrict(curves,direct,roof)):
        for q,w in row:
            if q < minimum[i]:
                events.append((w-baseline[i],i,minimum[i]-q))
    current = [0]*len(curves)
    hist = Counter(current)
    output = []
    for delta, group in groupby(sorted(events), key=lambda e:e[0]):
        for _,i,amount in group:
            require(delta>0 and current[i]<amount, 'unexpected release event')
            hist[current[i]] -= 1
            hist[amount] += 1
            current[i] = amount
        count = _needed(hist,deficit)
        if count is not None and (not output or output[-1][1] != count):
            output.append([delta,count])
    require(output, 'primary ratio cannot be met')
    return output

def range_of_requirements(curves,direct,plan,classes,roof,tolerance):
    """Minimum and maximum required spend over a product of exchange classes."""
    low = high = sum(row[0][0] for row in restriction(curves,direct,plan,roof,tolerance))
    for item in classes:
        deltas = []
        for i,base in zip(item['ids'],item['low'],strict=True):
            upper = base + item['checks']
            values = [restriction([curves[i]], [direct[i]], [q], roof, tolerance)[0][0][0]
                      for q in (base,upper)]
            if plan[i] == upper:
                low -= values[1]-values[0]
                high -= values[1]-values[0]
            deltas.append(values[1]-values[0])
        deltas.sort()
        n = item['higher']
        low += sum(deltas[:n])
        high += sum(deltas[-n:])
    return [low,high]


def stress(table, reference, roof, budget):
    """No added burden and least possible maximum burden, in integer cm."""
    _,direct,curves = table
    threshold = frontier(curves,direct,reference,roof,budget)
    first, last = threshold[0][0], threshold[-1][0]
    targets = sorted({first, last, *(t for t in (100000,200000,400000,800000) if t>=first)})
    schedules = []
    for t in targets:
        example = release(curves,direct,reference,roof,t,budget)
        plan = example['plan']
        require(plan is not None and sum(plan)<=budget, 'insufficient plan')
        cost = contrast(curves,reference,plan)
        require(cost['longer'] == example['changes'] and cost['longest_increase_cm'] <= t,
                'wrong transfer plan')
        schedules.append(dict(tolerance=t, **example, contrast=cost))

    optimum = []
    for tol in [0,first,100000]:
        allowed = restriction(curves,direct,reference,roof,tol)
        minimum = sum(row[0][0] for row in allowed)
        cap = max(minimum,budget)
        proof = optimize(allowed,cap)
        check_allocation(allowed,cap,proof)
        n,_,_ = ties(allowed,direct,cap,proof)
        opt = proof['choices']
        stats = contrast(curves,reference,opt)
        require(stats['longest_increase_cm']<=tol,'tolerance failed')
        optimum.append(dict(tolerance=tol, minimum_budget=minimum, cap=cap, proof=proof, optima=n,
                            contrast=stats, metrics=metrics(table,opt)))
    return dict(steps=threshold, fewest_changed=schedules, shortest=optimum)


def study():
    table = catalog('250m')[1]
    _, direct, curves = table
    entries = parse(gzip.decompress((HERE/'allocations.json.gz').read_bytes()))['250m']
    budget = 18300
    t, w = [e for e in entries if e['cap'] == budget]
    require([t['objective'],w['objective']] == ['total','worst'], 'wrong cap pair')
    check_record(table,t)
    check_record(table,w)
    first, second = t['proof']['choices'], w['proof']['choices']
    roof = Fraction(*w['costs']['maximum'])
    primary = restrict(curves,direct,roof)

    a = exchanges(curves,t['proof'],t['optima'])
    b = exchanges(primary,w['proof'],w['optima'])
    require({i for c in a for i in c['ids']}.isdisjoint(
            i for c in b for i in c['ids']), 'overlapping alternatives')
    require(invariant(curves,first,second,a) and invariant(curves,second,first,b),
            'outcomes depend on the arm of a tie')
    full = envelope(curves,first,a)
    original = stress(table,first,roof,budget)
    all_ties = stress(table,full,roof,budget)
    delta = original['steps'][0][0]
    sensitivity = [[t,*range_of_requirements(curves,direct,first,a,roof,t)]
                   for t in (0,delta-1,delta)]
    require(sensitivity[1][1] > budget >= sensitivity[2][2], 'sensitivity changes threshold')
    return dict(budget=budget, primary=w['costs']['maximum'],
                order=t['pair_digest'], count=t['optima']*w['optima'],
                total_classes=a, minimax_classes=b, comparison=contrast(curves,first,second),
                sensitivity=sensitivity, envelope=full, selected=original, robust=all_ties)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--create', type=Path, help='new output folder for comparison')
    args = parser.parse_args()
    output = args.create or HERE
    if args.create:
        output.mkdir(parents=True,exist_ok=True)
    result = study()
    raw = (json.dumps(result, sort_keys=True, separators=(',',':'))+'\n').encode('ascii')
    digest = compare_file(output/'comparison.json.gz',raw,create=bool(args.create))
    print('Uncompressed SHA-256',digest)
    print(result['count'], 'pairs of allocations', result['comparison'])
    print('Required spend',result['sensitivity'])
    for label in ('selected','robust'):
        block = result[label]
        print(label,len(block['steps']),block['steps'][0],block['steps'][-1])
        for entry in block['shortest']:
            print(entry['tolerance'],entry['cap'],entry['optima'],entry['metrics']['sum_cm'],
                  entry['contrast'])


if __name__ == '__main__':
    main()
