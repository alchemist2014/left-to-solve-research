"""Check the reflection claims for every subset of the integer interval [0, 12]."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
import json


def difference_counts(marks):
    return Counter(y - x for x, y in combinations(sorted(marks), 2))


def check():
    limit = 12
    centers_tested = 0
    low_cap_centers = 0
    tested_by_cap = Counter()
    for mask in range(1 << (limit + 1)):
        parent = {x for x in range(limit + 1) if mask & (1 << x)}
        multiplicities = difference_counts(parent)
        cap = max(multiplicities.values(), default=0)
        tested_by_cap[cap] += 1
        for center in range(2 * limit + 1):
            fiber = {x for x in parent if center - x in parent}
            half = {x for x in fiber if 2 * x <= center}
            assert len(fiber) <= 2 * len(half)
            for d, number in difference_counts(half).items():
                assert 2 * number <= multiplicities[d]
            if cap <= 3:
                pair_sums = [x + y for x, y in combinations_with_replacement(half, 2)]
                assert len(pair_sums) == len(set(pair_sums))
                low_cap_centers += 1
            centers_tested += 1
    witness = range(5)
    assert max(difference_counts(witness).values()) == 4
    half = {x for x in witness if 4 - x in witness and 2 * x <= 4}
    assert sorted(half) == [0, 1, 2]
    assert {(x,y) for x,y in combinations_with_replacement(sorted(half),2) if x+y==2} == {(0,2),(1,1)}
    return dict(interval=[0,limit], subsets=sum(tested_by_cap.values()),
                subsets_by_difference_cap=dict(sorted(tested_by_cap.items())),
                centers_tested=centers_tested, sidon_checks_at_cap_at_most_three=low_cap_centers,
                cap_four_witness=dict(parent=list(witness),center=4,half=sorted(half),repeated_sum=2))


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
