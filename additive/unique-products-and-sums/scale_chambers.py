"""Certify the local [2a,9a] window over all real slopes by exact order cells."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
import json


def prefixes():
    branches = [(0, 1)]
    survivors = []
    while branches:
        prefix = branches.pop()
        survivors.append(prefix)
        for end in range(prefix[-1]+1, 2*prefix[-1]+2):
            offsets = prefix + (end,)
            pairs = Counter(map(sum, combinations_with_replacement(offsets, 2)))
            companions = [v for v in range(end+1) if pairs[v] == 1]
            if max(pairs.values()) > 2:
                continue
            if max(Counter(i+j for i in offsets for j in companions).values()) <= 2:
                branches.append(offsets)
    return sorted(survivors)


def chambers(labels, m):
    # A putative mark at most 9s is a sum of at most nine labels.
    words = {(0, 0)}
    layer = words.copy()
    for _ in range(9):
        layer = {(i+d, j+e) for i,j in layer for d,e in labels}
        words.update(layer)
    words.add((9, 0))
    # Equalities within one degree cannot depend on s. Group by degree.
    offsets = {}
    for d, e in words:
        offsets.setdefault(d, set()).add(e)
    slopes = set()
    for i, j in combinations(sorted(offsets), 2):
        diffs = {x-y for x in offsets[i] for y in offsets[j]}
        slopes.update(Fraction(k, j-i) for k in diffs if k > m*(j-i))
    boundaries = sorted(slopes)
    samples = list(boundaries)
    left = Fraction(m)
    for right in boundaries:
        samples.append((left+right)/2)
        left = right
    samples.append(left+1)
    return samples, len(boundaries)


def check(labels, s):
    a = s.numerator
    scaled_labels = {d*a+e*s.denominator for d,e in labels}
    positive = []
    # Count directly in increasing physical order. Every pair of positive marks
    # at the current target uses two previously decided marks.
    known = set()
    for v in range(a, 9*a+1):
        n = sum(1 for x in positive if 2*x <= v and v-x in known)
        label = v in scaled_labels
        if n > (1 if label else 2):
            return Fraction(v, a)
        if (label and n == 0) or (not label and n == 1):
            positive.append(v)
            known.add(v)
    raise AssertionError(('sample survived', labels, s))


def main():
    rows = []
    for t in prefixes():
        for terminal in (False, True):
            labels = {(1, v) for v in t}
            if terminal:
                labels.add((2,-1))
            samples, boundaries = chambers(labels, t[-1])
            last = max(check(labels,s) for s in samples)
            rows.append(dict(offsets=t,terminal=terminal,point_cells=boundaries,
                             interval_cells=boundaries+1,largest_sample_failure=str(last)))
    witnesses = {}
    for name, marks in [('lower',[0,1]),('upper',[0,1,2,3,5,7])]:
        counts = Counter(map(sum, combinations_with_replacement(marks,2)))
        assert max(counts.values())<=2
        witnesses[name]=sorted(v for v,n in counts.items() if n==1 and 2<=v<=9)
    assert witnesses == {'lower':[2],'upper':[9]}
    print(json.dumps(dict(families=rows,
                          point_cells=sum(r['point_cells'] for r in rows),
                          interval_cells=sum(r['interval_cells'] for r in rows),
                          finite_endpoint_witnesses=witnesses),indent=2))


if __name__=='__main__':
    main()
