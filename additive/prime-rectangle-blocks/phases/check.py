"""Finite checks of the two alignments, independent of analytic hypotheses."""
from itertools import product, combinations
from collections import Counter
from json import dumps


def check(b, chosen, heights, stats):
    # Base representatives for selected columns, one lift per active pair.
    period = 2*b
    tag = dict(zip(chosen, heights))
    def terminal(w, r):
        m, w = divmod(w, period)
        return tag[w][r]+4*m
    def score(w, r):
        return b*terminal(w, r)-2*w
    def selected(w):
        return w % period in tag
    # Translate far enough to make every relevant argument nonnegative.
    anchors = [(w+period*10, r) for w in chosen for r in [0, 1]]
    highest = max(score(*a) for a in anchors)
    for x, parity in anchors:
        if score(x, parity) != highest:
            continue
        Y = terminal(x, parity)
        assert Y >= 2 and not selected(x+b)
        extra = 1-parity
        peak = max(score(w, extra) for w in chosen)
        for v in chosen:
            if score(v, extra) != peak:
                continue
            z = v+period*(1+(Y-terminal(v, extra))//4)
            j = terminal(z, extra)
            assert j-Y in [1, 3] and z > x and j >= 2
            target = z+b
            assert not selected(target)
            n = (z-x+period-1)//period
            assert x+b+period*(n-1) < target <= x+b+period*n
            for k in range(n+1):
                start, end = x-b+1+period*k, x+b+period*k
                assert not selected(end)
                assert terminal(end-b, parity) == Y+4*k
                cols = [w for w in range(start, end) if selected(w)]
                assert len(cols) == b//2
                for w in cols:
                    # The final zero in each parity must lie below the main row.
                    for r in range(2):
                        assert terminal(w, r)-2 < Y+4*k
                if k:
                    assert j+1 <= Y+4*k
                    for w in cols:
                        if w < target:
                            assert terminal(w, extra) <= j
            stats['alignments'] += 1
            stats['distance_'+str(n)] += 1
            stats['partial_final_block'] += int(target != x+b+period*n)
            stats['height_plus_one'] += int(any(selected(w) and terminal(w, extra) == Y+1
                                                for w in range(x-b+1, x+b)))


def run(b, edges):
    stats = Counter()
    # Even the active sets that have no shift exchanging the two colors are included.
    for active in combinations(range(b), b//2):
        for lifts in product(range(2), repeat=b//2):
            chosen = tuple(i+b*t for i, t in zip(active, lifts))
            pairs = tuple(product(edges, (i+1 for i in edges)))
            for heights in product(pairs, repeat=b//2):
                stats['patterns'] += 1
                check(b, chosen, heights, stats)
    return dict(stats)


print(dumps({b:run(b, values) for b,values in [
    (2, range(-18,20,2)), (4, range(-8,10,2)), (6, (-4,0,4)), (8,(-2,2))
]}, sort_keys=True, indent=2))
