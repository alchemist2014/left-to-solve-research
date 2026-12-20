"""Exhaustive checks for two hidden closures on apex trees.

Run with Python 3.11+ and assertions enabled. No nonstandard imports.
"""
from collections import defaultdict
from fractions import Fraction
from functools import cache
import json

if not __debug__:
    raise RuntimeError('Enable assertions to run the checks.')


def witness():
    """Arm prices, outgoing tree arcs, two-cut prior and integer scale."""
    arms = dict(zip("abcde", [50, 51, 67, 50, 50]))
    links = dict(zip("ABCDEUXY", ["au", "bu", "cx", "dy", "ey", "ux", "xt", "yt"]))
    weights = dict(zip(["AY", "UC", "UY", "XD", "XE", "DE"], [44, 3, 7, 1464, 1464, 1464]))
    return arms, links, weights, 100000


def check_arms(arms, links, weights):
    """Exhaust all candidate first and second arms for disjoint failed subtrees."""
    parent = {v: (name, u) for name, (v, u) in links.items()}
    assert len(parent) == len(links)
    paths = {}
    for start in arms:
        path = []
        v = start
        while v != 't':
            f, v = parent[v]
            assert f not in path
            path.append(f)
        paths[start] = frozenset(path)
    d = {f: min(arms[a] for a, p in paths.items() if f in p) for f in links}
    best = {}
    possible = defaultdict(list)
    for w, mass in weights.items():
        assert mass > 0 and len(set(w)) == len(w) == 2
        assert set(w) <= links.keys()
        assert all(len(p.intersection(w)) < 2 for p in paths.values())
        best[w] = min(arms[a] for a, p in paths.items() if not p.intersection(w))
        for f in w:
            possible[f].append(w)
    m = {f: sum(weights[w] for w in worlds) for f, worlds in possible.items()}
    after = {}
    for f, worlds in possible.items():
        choices = {}
        for a, p in paths.items():
            if f in p:
                continue
            total = m[f] * arms[a]
            for w in worlds:
                for g in p.intersection(w):
                    total += weights[w] * (d[g] + best[w])
            choices[a] = total
        after[f] = choices
    first = {}
    for a, p in paths.items():
        first[a] = sum(weights.values()) * arms[a] + sum(
            m[f] * d[f] + min(after[f].values()) for f in p if f in m)
    return {
        'informed': sum(weights[w] * opt for w, opt in best.items()),
        'second': after, 'first': first, 'online': min(first.values())
    }


def physical(arms, links, weights, scale=1, step=0):
    """Exhaust every possible local observation and all undirected moves.

    Compute weighted cost from each vertex in any posterior set. If local
    revelation separates worlds, the result is the sum of child costs.
    Otherwise the best next edge is certainly open. Before the next
    informative vertex or destination there is an optimal simple walk.
    Bellman-Ford thus terminates after at most |V|-1 rounds per posterior.
    """
    incident = defaultdict(dict)
    for a, length in arms.items():
        incident['s'][a] = (a, length * scale)
        incident[a][a] = ('s', length * scale)
    assert arms.keys().isdisjoint(links)
    for f, (a, b) in links.items():
        incident[a][f] = (b, step)
        incident[b][f] = (a, step)
    assert all(set(w) <= links.keys() and len(set(w)) == len(w) == 2 for w in weights)
    assert len({frozenset(w) for w in weights}) == len(weights)

    @cache
    def solve(worlds):
        costs = {'t': 0}
        moves = []
        mass = sum(weights[w] for w in worlds)
        for v, adj in incident.items():
            if v == 't':
                continue
            parts = defaultdict(set)
            for w in worlds:
                parts[frozenset(adj).intersection(w)].add(w)
            if len(parts) > 1:
                costs[v] = sum(solve(frozenset(b))[v] for b in parts.values())
            else:
                closed = next(iter(parts))
                moves.extend((v, u, price * mass) for f, (u, price) in adj.items() if f not in closed)
        for _ in range(len(incident) - 1):
            changed = False
            for v, u, length in moves:
                if u in costs and (v not in costs or costs[v] > costs[u] + length):
                    costs[v] = costs[u] + length
                    changed = True
            if not changed:
                break
        assert all(costs[v] <= costs[u] + length for v, u, length in moves)
        return costs

    informed = sum(solve(frozenset([w]))['s'] for w in weights)
    online = solve(frozenset(weights))['s']
    return dict(online=online, informed=informed, ratio=str(Fraction(online, informed)),
                posteriors=solve.cache_info().currsize, vertices=len(incident), edges=len(links)+len(arms))


def verify(constructor):
    arms, links, weights, scale = constructor()
    assert all(isinstance(d, int) and d > 0 for d in arms.values())
    reduced = check_arms(arms, links, weights)
    zero = physical(arms, links, weights)
    actual = physical(arms, links, weights, scale, 1)
    assert (zero['online'], zero['informed']) == (reduced['online'], reduced['informed'])
    assert actual['online'] >= scale * reduced['online']
    assert scale * reduced['online'] > 3 * actual['informed']
    return {'arms': reduced, 'zero': zero, 'positive': actual}


def main():
    result = verify(witness)
    assert result['arms']['first'] == dict(zip('abcde', [667465, 667467, 737433, 667467, 667467]))
    assert result['arms']['informed'] == 222463
    assert result['positive']['informed'] == 22246310400
    assert result['positive']['online'] == 66746522132
    assert result['zero']['posteriors'] == result['positive']['posteriors'] == 26
    assert Fraction(66746500000, 22246310400) > Fraction(300034, 100000)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()

