"""Exact tests of the finite envelope and the cyclic expected endpoint counts."""
import json
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import isqrt
from pathlib import Path
import runpy

counts = Counter()


def integer_check(marks, thresholds=None, positions=None):
    n = len(marks)
    d = marks[-1] - marks[0]
    values = [a - marks[0] for a in marks]
    sums = sorted(a + b for a, b in combinations_with_replacement(values, 2))
    assert len(sums) == len(set(sums))
    t = len(sums)
    gaps = [b - a for a, b in zip(sums, sums[1:])]
    D = max(n * n, d)
    k = isqrt((D * D - 1) // n) + 1
    a = F(n, D + k)
    V = n*k + k*(k-1) - F((n*k)**2, D+k)
    assert V >= 0
    if thresholds is None:
        thresholds = list(range(1, max(gaps) + 2))
    if positions is None:
        positions = list(range(d+1))
    envelope = []
    for x in positions:
        y = F((x+k)*V, k*k)
        rounded = isqrt((y.numerator * 1024**2) // y.denominator)
        if rounded**2 * y.denominator < y.numerator * 1024**2:
            rounded += 1
        c = a*k + F(rounded, 1024)
        ax = a*x
        bound = ax*ax/4 + ax*c + c*c/2 + (ax+c)/2
        # Count actual unordered endpoint sums independently at both ends.
        left = bisect_right(sums, x)
        right = t - bisect_right(sums, 2*d-x-1)
        assert max(left, right) <= bound
        envelope.append((x, left + right))
        counts['finite_endpoint_bounds'] += 2
    for u in thresholds:
        excess = sum(max(0, g-u) for g in gaps)
        for x, mass in envelope:
            assert excess >= 2*x-u*mass
            counts['two_endpoint_clipping'] += 1
        if d <= 18:
            occupied = set(sums)
            assert excess == sum(not any(z in occupied for z in range(i+1,i+u+1))
                                 for i in range(2*d-u+1))
    counts['integer_presentations'] += 1


def cyclic_check(marks, m):
    n = len(marks)
    all_cuts = [sorted((v-u) % m for v in marks) for u in range(m)]
    sums = [sorted(a+b for a,b in combinations_with_replacement(c, 2)) for c in all_cuts]
    first_counts = Counter((c[0]+u) % m for u,c in enumerate(all_cuts))
    weights = sorted(first_counts.values(),reverse=True)
    for e in range(1,n+1):
        most = sum(weights[:e])
        for k in range(1,m+1):
            assert most <= e*k + F(m*m,m+n*k)
            counts['ambient_transfer_checks'] += 1
    outgoing = {v:min((z-v)%m for z in marks if z!=v) for v in marks}
    assert len(set(outgoing.values())) == n
    for u in range(1,n+2):
        for c,z in zip(all_cuts,sums):
            assert z[1]-z[0] == c[1]-c[0]
        counts['cyclic_first_gap_cuts'] += m
    for x in range(1,min(m-1,n*(n-1))+1):
        off = sum(i + j <= x for i,j in combinations(range(x+1),2))
        diag = x//2+1
        mass = sum(bisect_right(s,x) for s in sums)
        assert mass <= off + n*diag
        width = (x+1)//2
        missing = sum(min(x, 2*c[0]) for c in all_cuts)
        harmonic = sum((F(m*m,m+n*k) for k in range(1,width+1)), F(0))
        assert missing <= 2*harmonic
        for u in [1,2,4,8]:
            excess = sum(max(0,b-a-u) for s in sums for a,b in zip(s,s[1:]))
            assert excess >= 2*(m*x-2*harmonic-u*(off+n*diag))
            counts['cyclic_mean_tail_bounds'] += 1
    counts['cyclic_parents'] += 1


def all_moduli_transfer(marks, m):
    n = len(marks)
    preceding = [(v-marks[i-1]) % m for i,v in enumerate(marks)]
    assert sum(preceding) == m
    for e in range(1,n+1):
        most = sum(sorted(preceding,reverse=True)[:e])
        for k in range(1,m+1):
            assert most <= m + e*k - F(n*n*k,n+k-1)
            counts['arbitrary_modulus_finite_bounds'] += 1
        # Square only the positive part, so both sides have known signs.
        a = e*(n-1)
        lhs = max(0,most-m+n*n+a-e)
        assert lhs**2 <= 4*n*n*a
        counts['optimized_arbitrary_modulus_bounds'] += 1


def parents(limit, n):
    for rest in combinations(range(1,limit+1), n-1):
        marks = (0,*rest)
        differences = [b-a for a,b in combinations(marks,2)]
        if len(differences) == len(set(differences)):
            yield marks, differences


if __name__ == '__main__':
    for n in range(2,8):
        for marks, _ in parents(18,n):
            integer_check(marks)
    for m in range(3,32):
        for n in range(2,7):
            if n*(n-1)+1 > m:
                continue
            for marks, differences in parents(m-1,n):
                directed = differences + [m-z for z in differences]
                if len(set(directed)) == len(directed):
                    all_moduli_transfer(marks,m)
                    if m <= n*n:
                        cyclic_check(marks,m)
    singer = runpy.run_path(str(Path(__file__).with_name('singer.py')))['singer']
    def profile(k):
        return 4-k if k <= 2 else F(4,k)
    for k in range(2,1025):
        density = profile(k-1)-2*profile(k)+profile(k+1)
        assert density == (F(1,3) if k==2 else F(8,k*(k*k-1)))
        counts['integer_comparison_law_masses'] += 1
    examples = []
    for p in [43,73,127,251]:
        mod, base = singer(p)
        for ratio in [2,3,5]:
            larger = ratio * (p+1)**2
            diffs = [(a-b)%larger for a,b in product(base,repeat=2) if a!=b]
            assert len(set(diffs)) == len(diffs)
            assert larger-(max(base)-min(base)) >= larger-(mod-1)
            counts['larger_modulus_singer_examples'] += 1
        for shift in [0,mod//5,mod//3]:
            marks = sorted((a+shift)%mod for a in base)
            n,d = len(marks),marks[-1]-marks[0]
            thresholds = sorted({4,6,8,isqrt(n),2*isqrt(n),n//2,n})
            positions = sorted({min(d,2*n*n//u) for u in thresholds})
            integer_check(marks, thresholds, positions)
            sums = sorted(a+b for a,b in combinations_with_replacement(marks,2))
            gaps = [b-a for a,b in zip(sums,sums[1:])]
            u = isqrt(n)
            examples.append({'p':p,'shift':shift,'n':n,'u':u,
                             'excess':sum(max(0,g-u) for g in gaps),'max_gap':max(gaps)})
    print(json.dumps({'counts':dict(sorted(counts.items())),'singer_cuts':examples},
                     indent=2))
