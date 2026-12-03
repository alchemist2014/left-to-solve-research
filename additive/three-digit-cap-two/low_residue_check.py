"""Exact arithmetic stress tests for bounded offsets and finite contamination graphs."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
import json


def weight_at_most_two(bits):
    powers = [1 << i for i in range(bits)]
    return [0, *powers, *(a+b for a,b in combinations(powers, 2))]


def quotient_tests():
    tests = carries = 0
    marks = weight_at_most_two(12)
    for q in (1, 2, 3, 5):
        for m in range(1, 7):
            modulus = q << m
            for x in marks:
                for f in range(modulus):
                    h = (q*x+f)//modulus
                    assert h.bit_count() <= 2
                    carries += h != (x >> m)
                    tests += 1
    return {'offset_quotients': tests, 'including_low_carry': carries}


def transfer_tests():
    ylist = sorted({sum(1<<i for i in s)
                    for size in (2,3,4) for s in combinations(range(9,15), size)})
    # Test all sign-independent presence patterns of four selected lower marks:
    # both zero and positive quotients, actual interference and vanished interference.
    checks = contaminations = unique_lifts = 0
    for modulus,r in ((7,3),(12,4),(19,7)):
        hi = weight_at_most_two(15)
        for lowmask in range(16):
            fibers = [set() for _ in range(modulus)]
            for j,(u,h) in enumerate(((r-1,0),(r-2,0),(r-1,31),(0,57))):
                if lowmask >> j & 1: fibers[u].add(h)
            for v in range(r,modulus):
                for h in hi:
                    if v==r and h.bit_count()<=1 or (h*31 + (h>>5)*17 + v*3 + lowmask) % 11 < 4:
                        fibers[v].add(h)
            marks = [modulus*h+u for u,f in enumerate(fibers) for h in f]
            counts = Counter(x+y for x,y in combinations_with_replacement(marks, 2))
            base = Counter(x+y for x,y in combinations_with_replacement(fibers[r], 2))
            for y in ylist:
                correction = sum(0 in fibers[u] and y in fibers[2*r-u] for u in range(r))
                assert counts[modulus*y+2*r] == base[y]+correction
                if y.bit_count() > 2: assert correction == 0
                contaminations += correction > 0
                unique_lifts += base[y] == 1 and correction == 0
                checks += 1
    assert contaminations and unique_lifts
    return {'formulas':checks,'positive_contamination':contaminations,'singleton_lifts':unique_lifts}


def k4_checks():
    edges = list(combinations(range(6), 2))
    quads = list(combinations(range(6), 4))
    clique_free = checks = 0
    for mask in range(1 << len(edges)):
        marked = [set(edges[k]) for k in range(len(edges)) if mask >> k & 1]
        selected = {tuple(sorted(s)) for s in marked}
        pairs = Counter((2**a+2**b)+(2**c+2**d)
                        for (a,b),(c,d) in combinations_with_replacement(selected,2))
        has_clique = False
        for q in quads:
            clique = all(e in selected for e in combinations(q,2))
            assert (pairs[sum(1<<i for i in q)] == 3) == clique
            has_clique |= clique
            checks += 1
        clique_free += not has_clique
    return {'graphs':1<<len(edges),'quadruple_equivalences':checks,'clique_free_graphs':clique_free}


if __name__=='__main__':
    print(json.dumps({'quotients':quotient_tests(),'lifted_counts':transfer_tests(),
                      'four_cliques':k4_checks()},indent=2,sort_keys=True))
