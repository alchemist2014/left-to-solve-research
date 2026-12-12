"""Direct tests of reflection transversals and the labeled graph certificate."""
from itertools import combinations, combinations_with_replacement, product
from collections import Counter, defaultdict
import json


def cap(A):
    return max(Counter(y-x for x, y in combinations(sorted(A), 2)).values(), default=0)


def sidon(A):
    return len({x+y for x, y in combinations_with_replacement(A, 2)}) == len(A)*(len(A)+1)//2


def powerset(A):
    for i in range(len(A)+1):
        yield from combinations(sorted(A), i)


def transversals(V):
    for signs in product([-1, 1], repeat=len(V)):
        yield frozenset(x*y for x, y in zip(sorted(V), signs))


def certificate(V, S, edges, diag, stats):
    # Try all preselected signs by keeping only those that pass the diagonal tests.
    if not sidon(S):
        return None
    if any(2*x-y in V or y-2*x in V for x, y in product(S, repeat=2) if x != y):
        return None
    if any(abs(x+y-z) in V for z in S for x, y in combinations(S-{z}, 2)):
        return None
    screens = [diag[r] for r in S if r in diag]
    fixed = {abs(x) for clause in screens for x in clause}
    pre = next((B for B in transversals(fixed) if not any(c <= B for c in screens)), None)
    if pre is None:
        return None
    incident = defaultdict(list)
    for pair, two in edges.items():
        if not pair <= S:
            continue
        x, y = two
        a, b = abs(x), abs(y)
        if a in fixed or b in fixed:
            return None
        incident[a].append((pair, b, y))
        if a != b:
            incident[b].append((pair, a, x))
    unseen = set(V)
    B = set(pre)
    while unseen:
        start = min(unseen)
        todo = [start]
        vertices = {start}
        labels = set()
        pairs = set()
        loop = None
        while todo:
            v = todo.pop()
            for pair, w, y in incident[v]:
                if pair in pairs:
                    continue
                if pair & labels:
                    return None
                pairs.add(pair)
                labels.update(pair)
                if w == v:
                    if loop is not None:
                        return None
                    loop = y
                elif w in vertices:
                    return None
                else:
                    vertices.add(w)
                    todo.append(w)
        unseen.difference_update(vertices)
        if not pairs:
            if start not in fixed:
                B.add(start)
            continue
        stats['constructed_nonempty_components'] += 1
        root = abs(loop) if loop is not None else start
        B.add(-loop if loop is not None else root)
        seen = {root}
        todo = [root]
        while todo:
            v = todo.pop()
            for pair, w, y in incident[v]:
                if w not in seen:
                    seen.add(w)
                    B.add(-y)
                    todo.append(w)
        assert seen == vertices
    assert len(B) == len(V) and {abs(x) for x in B} == V
    return B


def examine(A, s, stats):
    # Double the integer parent after centering. Discard its midpoint, if present.
    X = {2*x-s for x in A} - {0}
    V = {x for x in X if x > 0 and -x in X}
    H = V | {-x for x in V}
    R = X-H
    k = len(R)
    if not k:
        return
    stats['parent_center_pairs'] += 1
    sums = {}
    for x, y in combinations_with_replacement(sorted(H), 2):
        if x+y:
            assert x+y not in sums
            sums[x+y] = (x, y)
    diag = {x:frozenset(sums[2*x]) for x in R if 2*x in sums}
    assert all(len(v)==2 for v in diag.values())
    edges = {}
    local = Counter()
    weight = Counter()
    for x, y in combinations(sorted(R), 2):
        assert x+y != 0
        if x+y not in sums:
            continue
        left, right = sums[x+y]
        edges[frozenset((x,y))] = (left, right)
        a, b = sorted([abs(left), abs(right)])
        weight[a,b] += 1
        for r in (x, y):
            for z in {left,right}:
                local[r,z] += 1
    assert max(local.values(), default=0) <= 1
    assert sum(v*v for v in weight.values()) <= 12*k*k
    assert sum(1 for x in R for y in R-{x} if 2*x-y in H) <= 2*k
    for B in transversals(V):
        assert sidon(B)
        for r in R:
            assert sidon(B | {r}) == (r not in diag or not diag[r] <= B)
            stats['single_extensions_tested'] += 1
    best = 0
    for T in powerset(R):
        S = frozenset(T)
        B = certificate(V, S, edges, diag, stats)
        stats['exterior_subsets'] += 1
        if B is None:
            continue
        stats['certificates'] += 1
        assert sidon(B | S), (A,s,S,B)
        best = max(best, len(S))
    assert best >= 1 and 14**2*best**2 >= k
    stats['max_exterior'] = max(k, stats['max_exterior'])
    stats['screened_diagonals'] += len(diag)
    stats['labeled_edges'] += len(edges)
    stats['loops'] += sum(w for (a,b),w in weight.items() if a==b)


def main():
    stats = Counter()
    for m in range(15):
        for inner in powerset(range(1, m)):
            A = sorted({0, m, *inner})
            if cap(A) > 2:
                continue
            stats['parents'] += 1
            centers = {x+y for x,y in combinations_with_replacement(A, 2)}
            # One representative for the empty fiber, plus every occupied sum.
            for s in sorted(centers | {-1}):
                examine(A, s, stats)
    print(json.dumps(dict(max_span=14, checks=stats), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
