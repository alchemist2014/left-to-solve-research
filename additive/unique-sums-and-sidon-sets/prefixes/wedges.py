"""Two short down-set tests for cap two, with an independent axial check."""
from collections import Counter
from itertools import combinations_with_replacement as pairs
from itertools import product

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


def check(D, atoms):
    # Radii are small. Mixed pairs from two nonzero points are already
    # determined when the sum of their coordinates is reached.
    targets = sorted(product(D, repeat=2), key=lambda p: (sum(p), p))
    required = {(0, 0)} | {(i, 0) for i in atoms} | {(0, i) for i in atoms}
    nodes = 0

    def feasible(k, marks, counts):
        nonlocal nodes
        nodes += 1
        if k == len(targets):
            return True
        x, y = p = targets[k]
        for choose in (False, True):
            if p in required and not choose:
                continue
            # Once the origin is selected, inserting the current point
            # contributes exactly its pair with zero at this position.
            if x and y and counts[p]+choose not in (0, 2):
                continue
            new = marks
            after = counts
            if choose:
                new = marks + [p]
                after = counts.copy()
                after.update((x+a, y+b) for a, b in new)
                if max(after.values()) > 2:
                    continue
            if feasible(k+1, new, after):
                return True
        return False

    assert not feasible(0, [], Counter())
    # Independent method. Fix each choice on the two axes, then the
    # interior is determined by parity. Recount pairs from scratch.
    choices = sorted(set(D)-set(atoms)-{0})
    tried = 0
    for bits in product([0, 1], repeat=2*len(choices)):
        tried += 1
        a = set(required)
        for i, x in enumerate(choices):
            if bits[2*i]:
                a.add((x, 0))
            if bits[2*i+1]:
                a.add((0, x))
        for x, y in targets:
            if x*y:
                c = sum(u+s == x and v+t == y
                        for (u, v), (s, t) in pairs(a, 2))
                if c % 2:
                    a.add((x, y))
        r = Counter((u+s, v+t) for (u, v), (s, t) in pairs(a, 2))
        assert max(r.values()) > 2
    print(f"Cap two on {D} squared. Excluded at {nodes} nodes, confirmed on {tried} axial choices.")


if __name__ == "__main__":
    check((0, 1, 2, 3, 4, 5), (1,))
    check((0, 2, 3, 4, 6), (2, 3))
