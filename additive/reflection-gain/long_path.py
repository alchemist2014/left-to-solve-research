"""One large connected example. Every graph edge has its own exterior pair."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from fractions import Fraction as Q
import json


def main():
    q = 128
    radii = [11**i for i in range(q)]
    core = set(radii) | {-x for x in radii}
    path = [(radii[0], radii[0])] + list(zip(radii, radii[1:]))
    labels = [(11**(q+i), x+y-11**(q+i)) for i,(x,y) in enumerate(path)]
    outside = {r for edge in labels for r in edge}
    parent = core | outside
    assert len(parent)==4*q and {x for x in parent if -x in parent} == core
    counts = Counter(b-a for a,b in combinations(sorted(parent),2))
    assert max(counts.values()) == 2
    sums = {x+y:(x,y) for x,y in combinations_with_replacement(sorted(core),2) if x+y}
    edges = {frozenset((r,t)):sums[r+t] for r,t in combinations(outside,2) if r+t in sums}
    assert edges == {frozenset(pair):edge for pair,edge in zip(labels,path)}
    # The loop fixes the root sign. Every child avoids its positive endpoint.
    B = outside | {-x for x in radii}
    size = len(B)
    assert len({a+b for a,b in combinations_with_replacement(B,2)}) == size*(size+1)//2
    p = Q(1,84)
    z = Q(1,36)
    fraction = Q(3,4) - 6*p - 4*z - 4*z/(1-2*z) - 37*z*p/(1-5*z)
    assert fraction > Q(3,7)
    print(json.dumps(dict(parent_size=len(parent), reflection_pairs=q, exterior=len(outside),
                          pure_path_edges=q-1, loops=1, attained=size,
                          distinct_sums=size*(size+1)//2, max_difference_count=2,
                          lower_bound_on_survival_ratio=str(fraction)),indent=2))


if __name__ == '__main__':
    main()
