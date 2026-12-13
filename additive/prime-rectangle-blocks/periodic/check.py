"""Finite tests of residue, gap and periodic-density estimates. Python 3.9+."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from json import dumps
from math import gcd, lcm

H = 10**30


def residue_tests():
    stats = Counter()

    def prefixes(d, residues, start, t, length):
        R = len(residues)
        assert 2*R*t < d
        period = d//gcd(d, t)
        assert period > 2*R
        hits = 0
        for m in range(1, length+1):
            hits += (start+(m-1)*t) % d in residues
            assert hits <= (m//period)*R + min(m % period, R)
            assert 2*hits <= m+2*R
            stats["prefixes"] += 1
            stats["more_than_half"] += 2*hits > m
            stats["past_first_period"] += m > period

    for d in range(3, 13):
        for R in range(1, (d-1)//2+1):
            for residues in combinations(range(d), R):
                for a,t in product(range(d), range(1, (d-1)//(2*R)+1)):
                    prefixes(d,residues,a,t,2*d+1)
    prefixes(35*H, (0,5*H,10*H), -35*H, 5*H, 56)
    # A counterexample if the small-step restriction is omitted.
    residues = (0,6,7)
    assert 2*sum((6*j)%12 in residues for j in range(7)) > 7+2*len(residues)
    return stats


def gap_tests(G, inclusive):
    # Multiply all lengths by four to work with integers.
    U = 4
    intervals = [(a,a+w) for a in (-4,-3,0,2,4,8) for w in range(1,U+1)]
    stats = Counter()
    for M in (2,3):
        for family in combinations(intervals, M):
            support = set()
            merged = []
            for a,b in family:
                support.update(range(a,b))
                if merged:
                    gap = a-merged[-1][1]
                    stats["threshold_gaps"] += gap == G
                    if gap < G or (inclusive and gap == G):
                        merged[-1][1] = max(b,merged[-1][1])
                        continue
                merged.append([a,b])
            assert all(b-a <= M*(U+G) for a,b in merged)
            label = {x:j for j,(a,b) in enumerate(merged) for x in range(a,b)}
            stats["families"] += 1
            for start,t in product((-7,-4,-3,1), (1,2,3,4,5,6,7,H+1)):
                hits = misses = 0
                first = None
                crosses = False
                for m in range(1,21):
                    x = start + (m-1)*t
                    hits += x in support
                    if x in label:
                        if first is None:
                            first = label[x]
                        crosses |= label[x] != first
                    else:
                        misses += 1
                    assert hits*t <= M*(t+U)
                    assert (m-misses)*t <= M*(t+M*(U+G))
                    stats["prefixes"] += 1
                    if crosses:
                        assert (misses+1)*t >= G
                        stats["crossing"] += 1
                        stats["crossing_step_below_gap"] += t < G
    return stats


def meet(a,d,b,e):
    """Common residue of two congruences, or None."""
    g = gcd(d,e)
    if (a-b)%g:
        return None
    j = ((b-a)//g * pow(d//g, -1, e//g)) % (e//g)
    return a+d*j, lcm(d,e)


@lru_cache(None)
def periodic(active,d,residues):
    # Split the support into disjoint classes. Apply inclusion-exclusion
    # only to the active target progressions, preserving duplicates.
    period = lcm(d, *(t for a,t in active))
    terms = []
    for r in residues:
        for size in range(1,len(active)+1):
            for block in combinations(active,size):
                sol = r,d
                for a,t in block:
                    sol = meet(*sol,a,t)
                    if sol is None:
                        break
                if sol is not None:
                    terms.append((1 if size%2 else -1, *sol))
    mass = sum(sign*(period//t) for sign,a,t in terms)
    assert 0 <= d*mass <= len(residues)*period
    assert mass <= sum(period//t for a,t in active)
    if period <= 256:
        assert mass == sum(x%d in residues and any(x%t == a for a,t in active)
                           for x in range(period))
    return period, mass, terms


def sweep(P,d,windows,stats):
    # P contains (start, positive step, length). Windows carry classes mod d.
    actual = {a+t*j for a,t,m in P for j in range(m)}
    spans = [(a, a+t*(m-1)+1, t) for a,t,m in P]
    endpoints = sorted({x for a,b,_ in spans+windows for x in (a,b)})
    stats["sweeps"] += 1
    recovered = set()
    for lo,hi in zip(endpoints,endpoints[1:]):
        active = tuple(sorted((a%t,t) for a,b,t in spans if a<=lo<b))
        res = tuple(sorted({r for a,b,S in windows if a<=lo<b for r in S}))
        if not active or not res:
            continue
        period,mass,terms = periodic(active,d,res)
        points = sorted(x for x in actual if lo<=x<hi and x%d in res)
        recovered.update(points)
        assert len(points) == sum(s*((hi-1-a)//t-(lo-1-a)//t) for s,a,t in terms)
        # The prefix error, multiplied by the period, is affine off marks.
        # At every mark evaluate both the value and the right limit.
        errors = [0, len(points)*period-mass*(hi-lo)]
        for j,x in enumerate(points):
            e = j*period-mass*(x-lo)
            errors.extend((e,e+period))
        assert max(errors)-min(errors) <= len(terms)*period
        assert len(terms) <= len(res)*(2**len(active)-1)
        stats["pieces"] += 1
        stats["pieces_with_period_enumerated"] += period <= 256
        stats["overlapping_active"] += len(active)>1
        stats["pieces_with_marks"] += bool(points)
        stats["max_period"] = max(stats["max_period"],period)
    assert recovered == {x for x in actual if any(a<=x<b and x%d in S for a,b,S in windows)}


def sweep_tests():
    small = list(product((-4,0,3),range(1,5),(1,4)))
    extra = [
        [(-4,1,12),(-4,2,8),(-2,2,7),(0,3,6),(3,3,1)],
        [(-6*H,H,3),(H,H+1,4),(6*H,7*H,1)],
        [(-H,H+1,9),(1,H+1,9),(1,H+3,8),(1-4*(H+3),2*(H+3),7),(1,H//2+1,1)]
    ]
    stats = Counter()

    def run(P):
        lo = min(a for a,t,m in P)
        hi = max(a+t*(m-1) for a,t,m in P)+1
        sweep(P,1,[(lo,hi,(0,))],stats)
        sweep(P,6,[(-5,4,(0,3)),(-1,8,(0,1,4)),(8,13,(1,3,5))],stats)
        if hi-lo > H:
            sweep(P,H+1,[(lo,hi,(0,1,H))],stats)
        stats["families"] += 1

    for k in range(1,4):
        for P in combinations(small,k):
            run(P)
    for P in extra:
        run(P)
    return stats


if __name__ == "__main__":
    print(dumps(dict(residue=residue_tests(), inclusive_gap=gap_tests(4,True),
                     strict_gap=gap_tests(2,False), periodic=sweep_tests()), indent=2))
