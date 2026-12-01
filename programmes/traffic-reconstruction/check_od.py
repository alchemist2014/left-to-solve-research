"""Enumerate path multisets first. Group by measured counts and compare all attainable totals."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from od_bounds import analyze


def check_family(origins, destinations, via, budget, queries):
    paths = [(s, *middle, t) for s in origins for t in destinations for middle in via]
    # This derives its observations directly from trips, independently of max flow and the criterion.
    groups = defaultdict(lambda: [set() for _ in queries])
    cases = 0
    for total in range(budget + 1):
        for trips in combinations_with_replacement(paths, total):
            counts = Counter((u, v) for trip in trips for u, v in zip(trip, trip[1:]))
            key = tuple(sorted((u, v, f) for (u, v), f in counts.items()))
            for values, (a, b) in zip(groups[key], queries):
                values.add(sum(trip[0] in a and trip[-1] in b for trip in trips))
            cases += 1
    for counts, observations in groups.items():
        for possible, (a, b) in zip(observations, queries):
            low, high, witnesses = analyze(counts, origins, destinations, a, b)
            assert possible == set(range(low, high + 1)), (counts, a, b, possible, low, high)
            assert bool(witnesses) == (len(possible) > 1)
    return cases, len(groups), len(groups) * len(queries)


if __name__ == '__main__':
    middle = [(), ('u',), ('v',), ('u', 'v')]
    for n, budget in [(2, 4), (3, 3)]:
        origins = tuple('ABC'[:n])
        destinations = tuple('XYZ'[:n])
        queries = [({s}, {t}) for s in origins for t in destinations]
        if n == 3:
            queries.extend([(set('AB'), set('XY')), (set('BC'), {'Z'}),
                            (set(), {'X'}), (set(origins), set(destinations))])
        print(n, 'terminals per side, totals for path multisets, count vectors, queries:',
              *check_family(origins, destinations, middle, budget, queries), flush=True)
    sample = [('A','J',3),('B','J',2),('J','X',4),('J','Y',1),('A','Z',1)]
    for t in 'XYZ':
        print('A to', t, analyze(sample, 'AB', 'XYZ', 'A', t))
