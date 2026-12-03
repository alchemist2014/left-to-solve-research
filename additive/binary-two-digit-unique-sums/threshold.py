"""Exact carry identities, four-vertex characterization, and finite affine controls."""
import itertools
import json
from collections import Counter


def edge_lookup(marks, i, j):
    return int(i >= 0 and j >= 0 and i != j and (1 << i) + (1 << j) in marks)


def unary(marks, i):
    return int(i >= 0 and (1 << i) in marks)


def predicted(marks, indices):
    edge = lambda i, j: edge_lookup(marks, i, j)
    power = lambda i: unary(marks, i)
    if len(indices) == 4:
        i, j, k, l = indices
        return edge(i, j)*edge(k, l) + edge(i, k)*edge(j, l) + edge(i, l)*edge(j, k)
    if len(indices) == 3:
        total = 0
        for i, j, k in (indices, indices[1:]+indices[:1], indices[2:]+indices[:2]):
            total += power(i)*edge(j, k) + edge(i-1, j)*edge(i-1, k)
        return total
    i, j = indices
    assert j - i >= 3
    return ((0 in marks)*edge(i, j) + power(i)*power(j)
            + power(i-1)*edge(i-1, j) + power(j-1)*edge(j-1, i)
            + edge(i-1, j-1)
            + edge(i-2, i-1)*edge(i-2, j)
            + edge(j-2, j-1)*edge(j-2, i))


def carry_check():
    # Include two empty trailing input positions so impossible outputs are covered.
    domain = [x for x in range(16) if x.bit_count() <= 2]
    tests = {d: [(s, sum(1 << i for i in s)) for s in itertools.combinations(range(6), d)
                 if d != 2 or s[1]-s[0] >= 3] for d in (2, 3, 4)}
    for mask in range(1 << len(domain)):
        marks = {a for i, a in enumerate(domain) if mask >> i & 1}
        actual = Counter(x+y for x, y in itertools.combinations_with_replacement(marks, 2))
        for cases in tests.values():
            for indices, target in cases:
                assert predicted(marks, indices) == actual[target], (marks, indices)
    return {"sets": 1 << len(domain), "targets": {d: (1 << len(domain))*len(v)
                                                   for d, v in tests.items()}}


def multipartite_check():
    n = 6
    pairs = list(itertools.combinations(range(n), 2))
    count = 0
    for mask in range(1 << len(pairs)):
        adj = [set() for _ in range(n)]
        for j, (a, b) in enumerate(pairs):
            if mask >> j & 1:
                adj[a].add(b)
                adj[b].add(a)
        active = [v for v in range(n) if adj[v]]
        multipartite = all(adj[a] == adj[b] for a, b in itertools.combinations(active, 2)
                           if b not in adj[a])
        def matching_count(a, b, c, d):
            return ((b in adj[a] and d in adj[c]) + (c in adj[a] and d in adj[b])
                    + (d in adj[a] and c in adj[b]))
        avoids_one = all(matching_count(*quad) != 1 for quad in itertools.combinations(range(n), 4))
        assert multipartite == avoids_one, mask
        count += avoids_one
    return {"labeled_graphs": 1 << len(pairs), "graphs_passing": count}


def affine_check():
    # All in-support marks that can contribute are included for each chosen target.
    # Off-support tests include noninteger normalized differences, negative differences,
    # and positive differences of popcount >=3. Also permit multiple simultaneous exceptions.
    count = 0
    for b, q in ((0, 1), (17, 1), (13, 2), (-3, 5), (19, 7)):
        exceptions = {e for e in range(48)
                      if (e-b) % q or (e-b)//q < 0 or ((e-b)//q).bit_count() > 2}
        for i in range(16, 19):
            for j in (i+1, i+4):
                x = (1 << i) + (1 << j)
                largest = max(exceptions) + b + q*x
                bit_bound = ((largest-b)//q).bit_length()
                words = {0, *(1 << k for k in range(bit_bound))}
                words.update((1 << k)+(1 << l)
                             for k, l in itertools.combinations(range(bit_bound), 2))
                marks = exceptions | {b+q*s for s in words if 0 <= b+q*s <= largest}
                for e in exceptions:
                    target = e + b + q*x
                    direct = [(a, target-a) for a in marks if a <= target-a and target-a in marks]
                    assert direct == [(e, b+q*x)], (b, q, e, direct)
                    count += 1
    return {"exact_exception_targets": count, "affine_settings": 5}


if __name__ == "__main__":
    print(json.dumps({"carry": carry_check(), "graph": multipartite_check(),
                      "affine": affine_check()}, indent=2, sort_keys=True))
