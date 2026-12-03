"""Finite adversarial checks for the signed arithmetic-grid proof. No dependencies."""
import collections
import itertools
import json


def word_state(value):
    if value < 0:
        return None
    w = bin(value)[2:]
    return (len(w) % 5, w.count("1") % 3,
            sum(i for i, bit in enumerate(w) if bit == "1") % 5,
            sum(u != v for u, v in zip(w, w[1:])) % 4, w[:3], w[-3:])


def normalization():
    placements = list(itertools.combinations(range(1, 7), 3))
    letters = (-5, -1, 1, 3)
    checked = 0
    for low in (-33, -1, 0, 17):
        for coeff in itertools.product(letters, repeat=3):
            states = set()
            for ix in placements:
                target = low + sum(a << (30 * i - 2) for a, i in zip(coeff, ix))
                states.add(word_state(target))
                checked += 1
            assert len(states) == 1, (low, coeff)
    return checked


def literal():
    p = [64 ** i for i in range(1, 8)]
    edges = [(a, b, r) for a, b in itertools.product((-1, 1, 3), (1, 3))
             if a != b for r in (-1, 2)]
    retained = tested = target_checks = symmetric_tests = 0
    for mask in range(1, 1 << len(edges)):
        edge_set = {e for i, e in enumerate(edges) if mask >> i & 1}
        base_marks = {r + a*x + b*y for a, b, r in edge_set for x, y in itertools.combinations(p, 2)}
        for additional in (set(), {3} | {4*x-2 for x in p}):
            marks = sorted(base_marks | additional)
            counts = collections.Counter(x+y for x,y in itertools.combinations_with_replacement(marks, 2))
            tested += 1
            if max(counts.values()) > 2:
                continue
            retained += 1
            assert len({(a, b) for a,b,r in edge_set}) == len(edge_set)
            asym = [e for e in edge_set if (e[1],e[0],e[2]) not in edge_set]
            for a,b,r in (asym or edge_set):
                if asym:
                    targets = [2*r+a*x+b*y+a*z+b*w for x,y,z,w in itertools.combinations(p,4)]
                else:
                    targets = [2*r+2*a*x+b*y+b*z for x,y,z in itertools.combinations(p,3)]
                assert len(targets) == len(set(targets))
                assert all(counts[v] == 1 for v in targets)
                target_checks += len(targets)
                if not asym:
                    symmetric_tests += len(targets)
    return dict(literal_hosts=tested, cap_two_hosts=retained, exact_target_tests=target_checks, symmetric_target_tests=symmetric_tests)


if __name__ == "__main__":
    print(json.dumps(dict(signed_grid_word_state_evaluations=normalization(), **literal()), indent=2))
