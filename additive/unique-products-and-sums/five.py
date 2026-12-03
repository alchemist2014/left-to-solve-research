"""Enumerate every subset of [0,16] and compute its full unordered sum multiplicities."""
from collections import Counter
from itertools import combinations_with_replacement
from math import gcd
from functools import reduce
import json


def orbit(S):
    if len(S) < 2:
        return tuple(range(len(S)))
    shift = tuple(x-S[0] for x in S)
    scale = reduce(gcd, shift)
    normal = tuple(x//scale for x in shift)
    return min(normal, tuple(normal[-1]-x for x in reversed(normal)))


model = [(), (0,), (0,1), (0,1,2), (0,1,2,3), (0,1,2,3,5), (0,1,2,3,5,7)]
classes = Counter()
for mask in range(1<<17):
    S = tuple(i for i in range(17) if mask>>i&1)
    reps = Counter(x+y for x,y in combinations_with_replacement(S,2))
    if max(reps.values(), default=0) <= 2 and sum(r==1 for r in reps.values()) <= 5:
        classes[orbit(S)] += 1
assert set(classes)==set(model)
print(json.dumps(dict(all_subsets=1<<17, representatives=[dict(marks=m,copies=classes[m])
                                                         for m in model]),indent=2))
