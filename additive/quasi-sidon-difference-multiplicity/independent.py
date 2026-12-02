"""Exact enumeration of the heavy/light triangle charge for integer sets."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from math import comb, lcm
import json


def audit(points, totals):
    sums = Counter(x + y for x, y in combinations_with_replacement(points, 2))
    deficit = sum(v - 1 for v in sums.values())
    starts = defaultdict(list)
    for x, y in combinations(points, 2):
        starts[y-x].append(x)
    excess = sum(max(0, len(xs) - 2) for xs in starts.values())
    collisions = Counter()
    triples = []
    scale = 1
    for t, xs in starts.items():
        r = len(xs)
        for x, y in combinations(xs, 2):
            key = ((x, y+t), tuple(sorted((x+t, y))))
            assert key[0] != key[1]
            collisions[key] += 1
        if r < 3:
            continue
        scale = lcm(scale, r*(r-1))
        for x, y, z in combinations(xs, 3):
            edges = (x+y+t, x+z+t, y+z+t)
            diagonals = (2*x+t, 2*y+t, 2*z+t)
            assert diagonals == (edges[0]+edges[1]-edges[2],
                                 edges[0]+edges[2]-edges[1],
                                 edges[1]+edges[2]-edges[0])
            triples.append((r, min(sums[s] for s in edges), diagonals))
    assert all(v in (1, 2) for v in collisions.values())
    assert len(collisions) == sum(comb(v, 2) for v in sums.values())
    assert sum(collisions.values()) == sum(comb(len(xs), 2) for xs in starts.values())
    totals['sets'] += 1
    totals['collision_pair_preimages'] += sum(collisions.values())
    totals['inner_midpoint_collisions'] += sum(1 for outer, inner in collisions
                                               if inner[0] == inner[1])
    totals['weighted_triples'] += len(triples)
    totals['positive_excess_sets'] += excess > 0
    for threshold in range(1, max(sums.values())+1):
        heavy = [s for s,v in sums.items() if v > threshold]
        budget = sum(sums[s]-1 for s in heavy)
        light_mass = 0
        heavy_load = Counter()
        for r, lightest, diagonals in triples:
            unit = scale//(r*(r-1))
            if lightest <= threshold:
                light_mass += 6*unit
            else:
                for diag in diagonals:
                    heavy_load[diag] += 2*unit
        covered = {x+y-z for x, y in combinations(heavy, 2) for z in heavy
                   if z not in (x, y)}
        assert all(d in covered and weight <= scale*sums[d]
                   for d, weight in heavy_load.items())
        heavy_mass = sum(heavy_load.values())
        assert light_mass + heavy_mass == scale*excess
        assert light_mass <= scale*threshold*(deficit-budget)
        assert heavy_mass <= scale*(len(covered)+deficit)
        bound = max(2*threshold**4*deficit, deficit**3)
        assert 2*threshold**3*(excess-deficit) <= bound
        totals['threshold_cases'] += 1


if __name__ == '__main__':
    totals = Counter()
    endpoint = 13
    for size in range(1, endpoint+2):
        for others in combinations(range(1, endpoint+1), size-1):
            audit((0,)+others, totals)
    print(json.dumps(dict(endpoint=endpoint, minimum=0, counts=dict(totals)), indent=2))
