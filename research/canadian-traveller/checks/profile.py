"""Falsification tests for the staged profile realization and hardness proofs.

Use unit edges, raw deletions, and an exact search over physical report sets.
There is no pricing oracle and there are no compressed road chains here.
"""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
import json

from checks.shared_cover import Roads, check, distances, minimal


class Graph(Roads):
    def __init__(self, count, ratio):
        check(type(count) is int and count > 0 and type(ratio) is Fraction
              and 1 <= ratio < 3, 'invalid graph parameters')
        self.g = ratio
        self.adj, self.edge = [], {}
        self.gates, self.tails = {}, []
        self.sources = [self.vertex() for _ in range(count)]
        self.targets = [self.vertex()]
        self.sites = self.sources + self.targets

    def path(self, u, v, n):
        check(n >= 1, 'empty connection')
        for _ in range(n-1):
            w = self.vertex()
            self.link(u, w)
            u = w
        self.link(u, v)

    def bundle(self, u, v, n):
        check(n >= 2, 'arm too short')
        while n:
            length = 3 if n % 2 else 2
            w = self.vertex() if length < n else v
            self.path(u, w, length)
            self.path(u, w, length)
            u, n = w, n - length

    def layers(self, u, a, b, n):
        check(n >= 1, 'empty safe prefix')
        start = [u]
        for level in range(1, n + 1):
            end = [a, b] if level == n else [self.vertex(), self.vertex()]
            for x, y in product(start, end):
                self.link(x, y)
            start = end


def validate(r, curve):
    check(type(r) is int and r >= 1 and curve and curve[-1] == 0
          and all(type(z) is int for z in curve)
          and all(1 <= a-b <= r for a, b in zip(curve, curve[1:])), 'invalid profile')


def arm_length(g, bound):
    """Least integral a with (3-g)a > g*bound and (g-1)a >= max(4,2*bound)."""
    check(type(g) is Fraction and 1 < g < 3 and type(bound) is int and bound >= 0,
          'invalid arm parameters')
    strict = (g*bound) // (3-g) + 1
    nonstrict = -(-max(4, 2*bound) // (g-1))
    return max(2, strict, nonstrict)


def realize(r, curve, g):
    validate(r, curve)
    data = Graph(r, g)
    t = data.targets[0]
    if len(curve) == 1:
        check(g > 1, 'final edge necessarily late at exact stretch')
        middle = data.vertex()
        for u in data.sites:
            data.bundle(u, middle, arm_length(g, 0))
        return data
    a = arm_length(g, curve[0]) if g > 1 else 2
    d = a + curve[0]
    if g > 1:
        middle = data.vertex()
        for u in data.sources:
            data.bundle(u, middle, a)
    for j, common in enumerate(curve):
        hub = t if common == 0 else data.vertex()
        start = len(data.edge)//2
        if common:
            data.path(hub, t, common)
        data.tails.append(range(start, start+common))
        for u in data.sources:
            split = hub if j == 0 else data.vertex()
            if j:
                data.path(split, hub, j)
            safe = d - j - common
            if g > 1:
                data.bundle(u, split, safe)
            else:
                other = data.vertex()
                data.layers(u, split, other, safe)
                if not j:
                    data.gates[u] = tuple(v for v, _ in data.adj[u])
                if j:
                    data.path(other, hub, j)
                else:
                    data.path(other, t, common)
    return data


def all_pairs(r, curve):
    """Extend a positive exact-distance profile to every ordered pair."""
    check(len(curve) >= 2, 'positive profile needed')
    data = realize(r, curve, Fraction(1))
    common = data.vertex()
    for s in data.sources:
        a, b = data.gates[s]
        data.link(a, common)
        data.link(b, common)
    return data


def exact_trials():
    cases = requests = prices = 0
    for r in range(1, 4):
        for m in range(1, 4):
            for drops in product(range(1, r+1), repeat=m):
                curve = [sum(drops[j:]) for j in range(m+1)]
                data = all_pairs(r, curve)
                queries = enumerate_queries(data, True)
                order = [(s, t) for t in data.sites for s in data.sites if s != t]
                incoming = {s: {e for _, e in data.adj[s]} for s in data.sources}
                ends = set().union(*incoming.values())
                check(len(ends) == sum(map(len, incoming.values())), 'overlapping last links')
                forward = []
                for (s, t), options in zip(order, queries, strict=True):
                    if t in data.targets:
                        forward.append(options)
                        check(all(not p & ends for p in options), 'shared final toll')
                    else:
                        check(all(p & incoming[t] for p in options), 'unpriced final step')
                for b, want in enumerate(curve):
                    # The forward DP is a lower bound. At zero, one further
                    # final link for each source is forced by the tests above.
                    check(minimum(forward, b) == want, 'forward minimum changed')
                    purchased = set(data.tails[b])
                    if not b:
                        purchased.update(data.edge[s, data.gates[s][0]] for s in data.sources)
                    check(len(purchased) == want + (0 if b else r), 'wrong purchase count')
                    check(all(any(len(p-purchased) <= b for p in opts) for opts in queries),
                          'unserved ordered pair')
                cases += 1
                requests += len(queries)
                prices += len(curve)
    return dict(exact_all_pairs=True, graphs=cases, requests=requests, prices=prices)


def reduction(r, sets, g, b):
    check(type(b) is int and b >= 1 and all(set() < s <= set(range(r)) for s in sets)
          and min(sum(i in U for U in sets) for i in range(r)) >= 2,
          'need two choices per element and a positive allowance')
    data = Graph(r, g)
    t = data.targets[0]
    hubs = [data.vertex() for _ in sets]
    for u in hubs:
        data.path(u, t, b+1)
    shared = [data.vertex() for _ in range(2 if g == 1 else 1)]
    for i, s in enumerate(data.sources):
        use = [u for u, U in zip(hubs, sets) if i in U] + shared
        if g == 1:
            for _ in range(2):
                p = data.vertex()
                data.link(s, p)
                for u in use:
                    data.link(p, u)
        else:
            for u in use:
                data.bundle(s, u, arm_length(g, b+1))
    return data


def enumerate_queries(data, complete):
    families = []
    for t in data.targets if not complete else data.sites:
        d = distances(data, t)
        check(all(d[-1][u] % 2 != d[-1][v] % 2 for u, v in data.edge), 'not bipartite')
        for s in data.sites:
            if s == t:
                continue
            check(all(row[s] == d[-1][s] for row in d), 'changed shortest distance')
            choices = minimal(data, s, t, d)
            check(choices, 'missing all-clear path')
            families.append(choices)
    return families


def minimum(families, b):
    # For a feasible common set and a witness of late edges P, it contains
    # some max(0, len(P)-b)-subset of P. Conversely any such subset suffices.
    plans = {frozenset(): 0}
    for i, family in enumerate(families):
        if any(len(path) <= b for path in family):
            continue
        choices = {frozenset(q) for p in family for q in combinations(p, len(p)-b)}
        future = set().union(*(p for f in families[i+1:] for p in f))
        nxt = {}
        for held, cost in plans.items():
            for extra in choices:
                active = (held | extra) & future
                total = cost + len(extra - held)
                if active not in nxt or total < nxt[active]:
                    nxt[active] = total
        plans = nxt
    return min(plans.values())


def reservations(curve):
    last = 1 + max((a - b for a, b in zip(curve, curve[1:])), default=0)
    result = []
    for n in range(1, last + 1):
        costs = [x + n*b for b, x in enumerate(curve)]
        best = min(costs)
        result.append((n, best, tuple(i for i, v in enumerate(costs) if v == best)))
    return result


def shape_trials(r, max_m, g):
    count = pairs = deleted = points = 0
    for m in range(1, max_m+1):
        for drops in product(range(1, r+1), repeat=m):
            target = [sum(drops[j:]) for j in range(m+1)]
            data = realize(r, target, g)
            queries = enumerate_queries(data, g > 1)
            result = [minimum(queries, b) for b in range(m+1)]
            check(result == target, 'profile mismatch')
            pairs += len(queries)
            count += 1
            points += len(result)
            deleted += (len(data.edge)//2) * (r + 1 if g > 1 else 1)
    return dict(graphs=count, requests=pairs, destination_deletions=deleted, prices=points)


def cover_trials(r, g, b):
    family = [{i for i in range(r) if code >> i & 1} for code in range(1, 1 << r)]
    count = pairs = deleted = 0
    for size in range(2, 5):
        for sets in combinations_with_replacement(family, size):
            if min(sum(i in U for U in sets) for i in range(r)) < 2:
                continue
            data = reduction(r, sets, g, b)
            queries = enumerate_queries(data, True)
            opt = next(k for k in range(1, size+1) if any(
                len(set().union(*c)) == r for c in combinations(sets, k)))
            check(minimum(queries, b) == opt, 'set-cover mismatch')
            count += 1
            pairs += len(queries)
            deleted += (len(data.edge)//2) * (r + 1)
    return dict(graphs=count, requests=pairs, destination_deletions=deleted)


def main():
    results = [exact_trials()]
    for g in (Fraction(1), Fraction(2)):
        for r in range(1, 4):
            stats = shape_trials(r, 3, g)
            results.append(dict(profile=True, g=str(g), r=r, **stats))
            for b in (1, 2):
                stats = cover_trials(r, g, b)
                results.append(dict(profile=False, g=str(g), r=r, b=b, **stats))
    print(json.dumps(results, indent=2))


if __name__ == '__main__':
    main()
