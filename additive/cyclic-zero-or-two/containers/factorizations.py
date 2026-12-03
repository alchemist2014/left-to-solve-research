"""Compare the support hypergraph to direct colour counts on every labelled one-factorization of K8."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from math import prod


def matchings(vertices):
    if not vertices:
        yield ()
        return
    first, *rest = vertices
    for mate in rest:
        for remainder in matchings([v for v in rest if v != mate]):
            yield ((first, mate),) + remainder


def main():
    vertices = range(8)
    all_pairs = list(combinations(vertices, 2))
    pair_index = {pair: index for index, pair in enumerate(all_pairs)}
    all_matchings = list(matchings(vertices))
    masks = [sum(1 << pair_index[p] for p in matching) for matching in all_matchings]
    containing = [[i for i, mask in enumerate(masks) if mask >> j & 1]
                  for j in range(len(all_pairs))]
    vertex_masks = [[(1 << x) | (1 << y) for x, y in matching] for matching in all_matchings]
    all_subsets = range(1 << 8)
    universe = (1 << len(all_subsets)) - 1

    @lru_cache(None)
    def supersets(support):
        return sum(1 << subset for subset in all_subsets if subset & support == support)

    def verify_colour(matching, cap):
        supports = frozenset(sum(choice) for choice in combinations(matching, cap + 1))
        direct = sum(1 << subset for subset in all_subsets
                     if sum(subset & pair == pair for pair in matching) <= cap)
        return supports, direct

    tests = {cap: [verify_colour(matching, cap) for matching in vertex_masks] for cap in (1, 2, 3)}
    stats = {cap: dict(admissible=Counter(), maximum_support_multiplicity=0) for cap in tests}
    count = 0

    def enumerate_partitions(unused, partition):
        nonlocal count
        if unused:
            first = (unused & -unused).bit_length() - 1
            for index in containing[first]:
                mask = masks[index]
                if mask & unused == mask:
                    enumerate_partitions(unused ^ mask, partition + (index,))
            return
        count += 1
        for cap, records in tests.items():
            exact = universe
            support_counts = Counter()
            for i in partition:
                supports, direct = records[i]
                exact &= direct
                support_counts.update(supports)
            independent = universe
            for support in support_counts:
                independent &= ~supersets(support)
            assert independent == exact
            bound = prod(range(1, 2 * (cap + 1), 2))
            max_multiplicity = max(support_counts.values())
            assert max_multiplicity <= bound
            stats[cap]['maximum_support_multiplicity'] = max(
                stats[cap]['maximum_support_multiplicity'], max_multiplicity)
            stats[cap]['admissible'][exact.bit_count()] += 1

    enumerate_partitions((1 << len(all_pairs)) - 1, ())
    assert count == 6240
    print(json.dumps(dict(vertices=8, labelled_factorizations=count, subsets_per_factorization=256,
                          caps=stats), sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
