"""Brute-force raw-edge checks for the all-pairs group coverage construction."""
from collections import deque
from fractions import Fraction
from itertools import combinations_with_replacement, product
import json

from checks.profile import Graph
from checks.shared_cover import check, distances


def build(family, prices, values):
    """Every set has two disjoint copies, each requires its entire tail."""
    n = len(values)
    check(family and n > 0 and len(prices) == len(family)
          and all(type(q) is int and q > 0 for q in prices)
          and all(type(v) is int and v > 0 and v%2 == 0 for v in values)
          and all(type(a) is set and a and all(type(i) is int for i in a) for a in family)
          and set().union(*family) == set(range(n)), 'bad set system')
    g = Graph(n+1, Fraction(2))
    g.prices, g.sets, g.values = prices, family, values
    t = g.targets[0]
    p = max(prices)
    d = g.d = max(3*p+1, max(values)+4, 8)
    middle = g.vertex()
    for i in g.sources:
        g.bundle(i, middle, d-p)
        if i < n:
            g.bundle(i, t, d + values[i])
    g.arms = []
    for cover, length in zip([*family, {n}], [*prices, 1], strict=True):
        replicas = []
        for _ in (0, 1):
            hub = g.vertex()
            for i in sorted(cover):
                g.bundle(i, hub, d-length)
            first = len(g.edge)//2
            g.path(hub, t, length)
            replicas.append(frozenset(range(first, first+length)))
        g.arms.append(replicas)
    g.initial = g.arms[-1][0]
    g.primary = [left for left, right in g.arms[:-1]]
    return g


def greedy_instance(k, gain):
    return build([{j} for j in range(k+1)], [k]+[1]*k, [gain]+[2]*k)


def labels(data, s, t, d):
    queue = deque([(s, 0, frozenset())])
    reachable = [[] for _ in data.adj]
    cap = 2*d[-1][s]
    while queue:
        u, time, paid = queue.popleft()
        if any(marks <= paid for _, marks in reachable[u]):
            continue
        reachable[u].append((time, paid))
        if u != t:
            for v, link in data.adj[u]:
                if time + 1 + d[-1][v] <= cap:
                    late = time+d[link][u] > 2*d[link][s]
                    queue.append((v, time+1, paid | {link} if late else paid))
    return {(time, paid) for time, paid in reachable[t]
            if not any(other < paid and z <= time for z, other in reachable[t])}


def solutions(data):
    results = {}
    for t in data.sites:
        d = distances(data, t)
        check(all(d[-1][u] % 2 != d[-1][v] % 2 for u, v in data.edge),
              'parity violated')
        for s in data.sites:
            if s == t:
                continue
            check(all(row[s] == d[-1][s] for row in d), 'distance changed')
            results[s, t] = labels(data, s, t, d)
    return results


def service(offers, paid):
    total = 0
    for options in offers.values():
        cost = min((w for w, needed in options if needed <= paid), default=None)
        if cost is None:
            return None
        total += cost
    return total


def complete(data, chosen):
    chosen = set(chosen)
    activated = set()
    for pair, group in zip(data.arms[:-1], data.sets, strict=True):
        if any(path <= chosen for path in pair):
            activated.update(group)
    return sum(data.values[i] for i in activated)


def validate(data):
    n = len(data.values)
    results = solutions(data)
    for (s, t), choices in results.items():
        if s in data.targets:
            want = {(data.d, frozenset())}
        elif t in data.sources:
            want = {(2*(data.d-max(data.prices)), frozenset())}
        else:
            want = {(data.d, chain)
                    for group, copies in zip([*data.sets, {n}], data.arms, strict=True)
                    if s in group for chain in copies}
            if s < n:
                want.add((data.d+data.values[s], frozenset()))
        check(choices == want, 'incorrect path options')
    return len(results)


def main():
    cases = requests = deleted = 0
    for groups in combinations_with_replacement([{0}, {1}, {0, 1}], 2):
        if len(set().union(*groups)) < 2:
            continue
        for costs in product([1, 2, 3], repeat=2):
            g = build(list(groups), list(costs), [2, 4])
            requests += validate(g)
            cases += 1
            deleted += (len(g.edge)//2) * len(g.sites)
    print(json.dumps(dict(graphs=cases, pairs=requests, destination_deletions=deleted), indent=2))


if __name__ == '__main__':
    main()
