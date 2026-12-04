"""Check all changes below eight with the high ternary digit language fixed."""
from collections import Counter
from itertools import combinations_with_replacement
import json
from math import comb


def census():
    # Only marks smaller than the target bound can be summands.
    digits = 10
    bound = 3**digits
    normal = {3**i + 3**j for i, j in combinations_with_replacement(range(digits), 2)}
    cutoff = 8
    canonical = {0} | normal
    high = sorted(n for n in canonical if cutoff <= n < bound)
    fixed_pairs = Counter(x+y for x, y in combinations_with_replacement(high, 2) if x+y < bound)
    exceptional_masks = []
    histograms = []
    for mask in range(2**cutoff):
        low = [i for i in range(cutoff) if mask & (1 << i)]
        counts = fixed_pairs.copy()
        counts.update(x+y for x in low for y in high if x+y < bound)
        counts.update(x+y for x,y in combinations_with_replacement(low, 2))
        singleton = {s for s, r in counts.items() if r == 1}
        tail_counts = [sum(3**e <= s < 3**(e+1) for s in singleton) for e in (6,7,8,9)]
        if set(low) == {n for n in canonical if n < cutoff}:
            assert singleton == {0,2}
            assert sum(r == 3 for r in counts.values()) == comb(digits,4)+comb(digits-1,2)
            exceptional_masks.append(mask)
        else:
            assert all(tail_counts), (mask, tail_counts)
        histograms.append(dict(mask=mask, singletons_by_length=tail_counts))
    return dict(digits=digits, cutoff=cutoff, total_profiles=len(histograms),
                upper_target_bound=bound, canonical_masks=exceptional_masks,
                bands_log3=[6,7,8,9], profiles=histograms)


if __name__ == '__main__':
    print(json.dumps(census(), indent=2))
