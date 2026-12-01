from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from occupancies import occupancy_ranges


def enumerate_observations(limit):
    # Each cell is (time, lane). Independent brute force over contiguous trips.
    cells = list(product(range(3), range(2)))
    routes = []
    for i in range(3):
        for j in range(i, 3):
            for lanes in product(range(2), repeat=j - i + 1):
                routes.append(tuple(zip(range(i, j + 1), lanes)))
    records = defaultdict(set)
    cases = 0
    for n in range(limit + 1):
        for trips in combinations_with_replacement(routes, n):
            occupancy = Counter(v for trip in trips for v in trip)
            starts = Counter(trip[0] for trip in trips)
            ends = Counter(trip[-1] for trip in trips)
            key = tuple(tuple(c[v] for v in cells) for c in (occupancy, starts, ends))
            records[key].add(sum(trip[0][1] == 0 and trip[-1][1] == 0 for trip in trips))
            cases += 1
    for (occupancy, starts, ends), values in records.items():
        layers = [{v: occupancy[i] for i, v in enumerate(cells) if v[0] == t} for t in range(3)]
        moves = [list(product(a, b)) for a, b in zip(layers, layers[1:])]
        result = occupancy_ranges(layers, moves,
                                  [(v[1], v, k) for v, k in zip(cells, starts)],
                                  [(v[1], v, k) for v, k in zip(cells, ends)], [0], [0])
        assert values == {x for lo, hi in result for x in range(lo, hi + 1)}
    print('Occupancy model:', cases, 'trip multisets;', len(records), 'observable datasets.')


if __name__ == '__main__':
    enumerate_observations(3)
    a, b = range(4), range(4, 8)
    moves = [[(i, 4 + j) for i in a for j in (i, (i + 1) % 4)]]
    layers = [dict.fromkeys(a, 1), dict.fromkeys(b, 1)]
    starts = [(i % 2, i, 1) for i in a]
    ends = [(j % 2, j, 1) for j in b]
    result = occupancy_ranges(layers, moves, starts, ends, [0], [0])
    assert result == [(0, 0), (2, 2)]
    print('Four-lane example:', result)
    assert occupancy_ranges(layers, [[]], starts, ends, [0], [0]) == []
    tested = 0
    for k in range(1, 7):
        n = 2 * k
        for r in range(1, 4):
            pre, post = range(n), range(n, 2 * n)
            layers = [dict.fromkeys(pre, r), dict.fromkeys(post, r)]
            turns = [[(i, n + j) for i in pre for j in (i, (i + 1) % n)]]
            got = occupancy_ranges(layers, turns, [(i % 2, i, r) for i in pre],
                                   [(j % 2, j, r) for j in post], [0], [0])
            assert {x for lo, hi in got for x in range(lo, hi + 1)} == set(range(0, k*r+1, k))
            tested += 1
    print(tested, 'cycle-family parameter pairs checked.')
