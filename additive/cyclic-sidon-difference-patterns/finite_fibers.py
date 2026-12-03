"""Finite exact checks of the exceptional directions, rational fibers and cut variance."""
from collections import Counter
from itertools import combinations, product
import json

from independent import field, produce


def bose_directions(p):
    # Enumerate the short direction classes by logarithms modulo p+1.
    exp, logs = field(p, 2)
    v = len(exp)
    tests = exceptional = 0
    for m in (1, 2, 3):
        if m > v:
            continue
        # A shared logarithmic shift permutes the projective directions.
        for other in combinations(range(1, v), m-1):
            shifts = (0,) + other
            hit = set()
            for direction in range(p+1):
                alpha = [exp[(-direction-c) % v] for c in shifts]
                # Here Frobenius is evaluated in the actual extension field.
                frob = [exp[p*logs[x] % v] for x in alpha]
                assert len(set(alpha)) == len(shifts)
                if any(x == y for x, y in zip(alpha, frob)) or any(
                        alpha[i] == frob[j] for i, j in combinations(range(m), 2)):
                    hit.add(direction)
                else:
                    assert len(set(alpha+frob)) == 2*m
            assert len(hit) <= m + m*(m-1)//2
            exceptional += len(hit)
            tests += 1
    return {'order': p, 'projective_direction_sets': tests,
            'exceptional_directions_total': exceptional}


def ruzsa_fibers(p):
    tests = arguments = max_hit = 0
    for m in range(1, min(3, p-1)+1):
        # Scaling x makes first pole 1. Translation by b_0 permutes the fibers.
        for rest in combinations(range(2, p), m-1):
            poles = (1,) + rest
            regular = [x for x in range(1,p) if all((a*x-1) % p for a in poles)]
            reciprocal = [[pow((a*x-1)%p,-1,p) for a in poles] for x in regular]
            for b in product(range(p), repeat=m):
                if not any(b):
                    continue
                vals = [sum(u*w for u,w in zip(b,row)) % p for row in reciprocal]
                multiplicity = max(Counter(vals).values(), default=0)
                assert multiplicity <= sum(w!=0 for w in b)
                tests += 1
                arguments += len(vals)
                max_hit = max(max_hit,multiplicity)
    return {'prime': p, 'frequency_vectors_and_poles': tests,
            'evaluated_regular_x': arguments, 'largest_fiber': max_hit}


def circular_cut_variances(family,p):
    v, pts, _ = produce(family,p)
    k = len(pts)
    points = set(pts)
    counts = [0]*v
    tests = 0
    for length in range(1,v+1):
        for origin in range(v):
            counts[origin] += (origin+length-1)%v in points
        assert sum(counts) == k*length
        assert sum((v*c-k*length)**2 for c in counts) <= p*v*length*(v-length)
        tests += v
    return {'family': family, 'order': p, 'interval_lengths': v,
            'individual_cut_counts': tests}


if __name__=='__main__':
    rows = {
        'bose_directions':[bose_directions(p) for p in (3,5,7,11,13)],
        'ruzsa_fibers':[ruzsa_fibers(p) for p in (3,5,7,11,13)],
        'variance':[circular_cut_variances(f,p) for f in ('bose','ruzsa')
                    for p in (3,5,7,11,13,17,19,23)]}
    print(json.dumps(rows,indent=2))
