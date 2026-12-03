"""Exhaust the five-position digit identities and six-vertex rank identity."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
import json


def digit_identities(nbits):
    vertices = range(nbits)
    edges = list(combinations(vertices, 2))
    triples = list(combinations(vertices, 3))
    quads = list(combinations(vertices, 4))
    supports = 0
    for mask in range(1 << len(edges)):
        graph = {edge for i, edge in enumerate(edges) if mask >> i & 1}

        def edge(i, j):
            return tuple(sorted((i, j))) in graph

        split = {triple: sum(edge(l-1,i) and edge(l-1,j) for l,i,j in
                              (triple, (triple[1],triple[0],triple[2]),
                               (triple[2],triple[0],triple[1]))) for triple in triples}
        four = {(1<<a)+(1<<b)+(1<<c)+(1<<d):
                sum((edge(a,b) and edge(c,d), edge(a,c) and edge(b,d),
                     edge(a,d) and edge(b,c))) for a,b,c,d in quads}
        for unary in range(1 << nbits):
            digits = {i for i in vertices if unary >> i & 1}
            marks = [1<<i for i in digits] + [(1<<i)+(1<<j) for i,j in graph]
            counts = Counter(x+y for x,y in combinations_with_replacement(marks,2))
            for i,j,k in triples:
                three = sum((i in digits and edge(j,k), j in digits and edge(i,k),
                             k in digits and edge(i,j)))
                assert counts[(1<<i)+(1<<j)+(1<<k)] == three + split[i,j,k]
            assert all(counts[target] == expected for target, expected in four.items())
            supports += 1
    return dict(digit_positions=nbits, supports=supports,
                three_bit_counts=supports*len(triples), four_bit_counts=supports*len(quads))


def rank_identity(n):
    edges = list(combinations(range(n), 2))
    good_graphs = 0
    checked_pivots = 0
    for mask in range(1 << len(edges)):
        adjacent = [[False for _ in range(n)] for _ in range(n)]
        for k,(i,j) in enumerate(edges):
            adjacent[i][j] = adjacent[j][i] = bool(mask >> k & 1)
        def even(a,b,c,d):
            x = adjacent
            return not ((x[a][b] and x[c][d]) ^ (x[a][c] and x[b][d])
                        ^ (x[a][d] and x[b][c]))
        if all(even(*q) for q in combinations(range(n),4)):
            good_graphs += 1
        for a,b in edges:
            if not adjacent[a][b]:
                continue
            if not all(even(a,b,i,j) for i,j in combinations(
                      [t for t in range(n) if t not in (a,b)],2)):
                continue
            labels = [(adjacent[a][i],adjacent[b][i]) for i in range(n)]
            for i,j in edges:
                x,y = labels[i],labels[j]
                assert adjacent[i][j] == (any(x) and any(y) and x!=y)
            checked_pivots += 1
    return dict(vertices=n, graphs=1<<len(edges), even_graphs=good_graphs,
                passing_edge_pivots=checked_pivots)


if __name__ == '__main__':
    print(json.dumps(dict(digit_counts=digit_identities(5),
                          rank_identity=rank_identity(6)), indent=2))
