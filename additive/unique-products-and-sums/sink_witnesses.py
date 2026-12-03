"""Direct subset census plus closed-SCC certificates, independently of the recurrence."""
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import json


def relations(root, others):
    options = {}
    for n in range(1, 11):
        value = n * root
        for coefs in product(*(range(1 + value // z) for z in others)):
            if sum(c*z for c,z in zip(coefs, others)) != value:
                continue
            supports = tuple(z for z,c in zip(others,coefs) if c)
            options.setdefault(supports, [n, dict(zip(others,coefs))])
    return options


def certified_bases(labels):
    found = []
    for core in combinations(labels, 3):
        outsider = next(z for z in labels if z not in core)
        outer = relations(outsider, core)
        if not outer:
            continue
        branches = [relations(z, [y for y in core if y != z]) for z in core]
        for choices in product(*branches):
            graph = dict(zip(core, choices))
            def access(z):
                visited = {z}
                for _ in range(2):
                    visited.update(y for node in tuple(visited) for y in graph[node])
                return len(visited) == 3
            if all(access(z) for z in core):
                rows = {z : branches[i][choices[i]] for i,z in enumerate(core)}
                rows[outsider] = next(iter(outer.values()))
                found.append(dict(core=core, rows=rows))
                break
    return found


def solve():
    expected = {(1,7,8,10), (1,9,12,14), (2,3,9,10), (2,5,13,14)}
    from math import gcd
    records = {}
    # All translated positive-generator primitive integer sets with diameter <=14.
    # Every subset including zero is visited, regardless of whether its gcd is one.
    for mask in range(1<<14):
        marks = [0] + [i+1 for i in range(14) if mask & (1<<i)]
        if gcd(*marks) != 1:
            continue
        multiplicities = Counter(a+b for a,b in combinations_with_replacement(marks,2))
        labels = tuple(sorted(v for v,r in multiplicities.items() if v and r==1))
        if max(multiplicities.values()) > 2 or len(labels) != 4:
            continue
        assert labels not in records
        records[labels] = dict(labels=labels, marks=marks, certificates=certified_bases(labels))
    assert set(records) == expected
    assert all(row['certificates'] for row in records.values())
    return dict(subsets_including_zero=1<<14, results=[records[k] for k in sorted(records)])


if __name__ == '__main__':
    print(json.dumps(solve(), indent=2))
