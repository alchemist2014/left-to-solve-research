"""Exact finite checks. Enumerate parents by pair sums, independent of arc incidence."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import isqrt
import json


def parents(limit, modulus=None):
    def extend(chosen, sums):
        if len(chosen) >= 2:
            yield chosen
        for x in range(chosen[-1] + 1, limit):
            new = [x + y for y in (*chosen, x)]
            if modulus:
                new = [v % modulus for v in new]
            if len(set(new)) == len(new) and not sums.intersection(new):
                yield from extend((*chosen, x), sums.union(new))
    yield from extend((0,), {0})


def fourth_root_ceil(x):
    value = isqrt(isqrt(x))
    return value + (value**4 < x)


def check(parent, modulus, counter, full=True):
    n = len(parent)
    k = fourth_root_ceil(n**3)
    scales = []
    t = n
    while t <= k*(k-1)//2:
        scales.append(t)
        t *= 2
    profiles = []
    for a in parent:
        if modulus:
            offsets = tuple(sorted((b-a) % modulus for b in parent))
        else:
            offsets = tuple(b-a for b in parent if b >= a)
        profiles.append(offsets)
    for span in scales:
        total = sum(sum(0 < b < 2*span for b in p) for p in profiles)
        assert total <= 2*span-1
        counter['arc incidence checks'] += 1
    nearest = [p[1] for p in profiles if len(p) > 1]
    assert len(nearest) == len(set(nearest))
    outcomes = []
    pair_minima = {}
    for anchor, offsets in zip(parent, profiles):
        worst = None
        for size in range(2, len(offsets)+1):
            if full:
                choices = combinations(offsets[1:],size-1)
            else:
                # One initial block and one evenly spaced block of every size.
                choices = {offsets[1:size], tuple(offsets[(i*(len(offsets)-1))//(size-1)]
                                                   for i in range(1,size))}
            for others in choices:
                members = (0, *others)
                sums = sorted({x+y for i,x in enumerate(members) for y in members[i:]})
                denominator = size*(size+1)//2
                assert len(sums) == denominator
                energy = sum((y-x)**2 for x,y in zip(sums,sums[1:]))
                if worst is None or energy*worst[1] < worst[0]*denominator:
                    worst = (energy,denominator)
                if modulus is None:
                    pair = (anchor, anchor + members[-1])
                    old = pair_minima.get(pair)
                    if old is None or energy*old[1] < old[0]*denominator:
                        pair_minima[pair] = (energy, denominator)
                counter['anchored subsets'] += 1
                if size >= k and scales:
                    # X averaged over scales has denominator 2^(J-1)*J.
                    common = scales[-1]//n
                    total_x = sum((1+sum(b<2*s for b in offsets))*(scales[-1]//s)
                                  for s in scales)
                    assert energy*total_x**2 >= n*n*len(scales)**3*common**2
                    counter['pointwise energy certificates'] += 1
        if worst:
            outcomes.append(worst)
    # Check every possible discontinuity in the uniform-in-eta quantile assertion.
    # Sort by exact energy per pair sum.
    for rank, (energy, t) in enumerate(sorted(pair_minima.values(), key=lambda v: Fraction(*v)),1):
        assert rank*len(scales)*t <= 64*n*n*energy
    counter['endpoint-pair rank checks'] += len(pair_minima)
    outcomes.sort(key=lambda v: Fraction(*v))
    for rank,(energy,t) in enumerate(outcomes,1):
        assert 64*n*n*energy >= rank*rank*len(scales)*t
    counter['parents'] += 1
    counter['rank checks'] += len(outcomes)


def main():
    finite, circle, large = Counter(), Counter(), Counter()
    for p in parents(26):
        check(p,None,finite)
    for m in range(3,36):
        for p in parents(m,m):
            check(p,m,circle)
    # Parabolic integer construction (distinct sums verified in each check).
    for prime in (11,23,47,97):
        a = tuple(2*prime*i + (i*i % prime) for i in range(prime))
        for space in (None,2*a[-1]+1):
            check(a,space,large,full=False)
    print(json.dumps({'integer parents containing 0 in [0,25]':finite,
                      'cyclic parents containing 0 at moduli 3..35':circle,
                      'structured parents, sizes 11,23,47,97 in both settings':large},
                     indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
