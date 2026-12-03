"""Enumerate small bipartite graphs and test both distance-three equality cases."""
from collections import Counter, deque
from itertools import combinations
import json


def distance_profile(rows, cols):
    vertices = range(rows + cols)
    tally = Counter()
    for code in range(1 << (rows * cols)):
        graph = [set() for _ in vertices]
        for x in range(rows):
            for y in range(cols):
                if code & (1 << (x * cols + y)):
                    graph[x].add(rows + y)
                    graph[rows + y].add(x)
        if any(len(graph[i] & graph[j]) >= 2 for i, j in combinations(range(rows), 2)):
            continue
        distance_three = 0
        components = []
        seen = set()
        for v in vertices:
            distance = {v: 0}
            queue = deque([v])
            while queue:
                x = queue.popleft()
                for y in graph[x] - distance.keys():
                    distance[y] = distance[x] + 1
                    queue.append(y)
            distance_three += sum(d == 3 for d in distance.values())
            if v not in seen:
                seen.update(distance)
                components.append(sorted(len(graph[x]) for x in distance))
        stars = all(sum(d > 1 for d in component) <= 1 for component in components)
        path = components == [[1, 1, 2, 2]]
        difference = len(vertices) - (code.bit_count() - distance_three // 2)
        assert difference >= 1
        assert (difference == 1) == (stars and len(components) == 1)
        assert (difference == 2) == ((stars and len(components) == 2) or path)
        tally[difference] += 1
    return dict(rows=rows, columns=cols, candidates=1 << (rows * cols),
                four_cycle_free=sum(tally.values()), first_equality=tally[1],
                second_equality=tally[2])


if __name__ == '__main__':
    print(json.dumps([distance_profile(m,n) for m in range(1,5) for n in range(m,5)], indent=2))
