"""Independent finite tests for the cyclic labeling obstruction.

Integer checks for the sliding-window argument and period identity.
These tests do not assume global uniqueness of differences above L.
"""
from collections import Counter, defaultdict
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run without Python optimization.")

counts = Counter()


def normalized(last):
    for mask in range(1 << last):
        yield (0,) + tuple(i+1 for i in range(last) if mask >> i & 1)


def inputs(last, max_run):
    for marks in normalized(last):
        edges = defaultdict(list)
        for x, y in combinations(marks, 2):
            edges[y-x].append((x, y))
        pairs = {}
        for d in range(1, max_run+1):
            if len(edges[d]) != 1:
                break
            pairs[d] = edges[d][0]
            yield marks, d, pairs.copy()


def geometry(P, v, L):
    k = len(P)
    w = L//2+1
    freq = Counter((b-a) % v for a in P for b in P)
    windows = [[(i, j+(x-j) % v) for i, x in enumerate(P)
                if (x-j) % v <= L] for j in range(v)]
    z = [sum(y < j+w for _, y in row) for j, row in enumerate(windows)]
    assert sum(z) == k*w
    assert sum(x*x for x in z) == w*freq[0]+2*sum((w-d)*freq[d] for d in range(1, w))
    variance = sum((v*x-k*w)**2 for x in z)
    excess = (freq[0]-k)//2 + sum(max(0, freq[d]-1) for d in range(1, L+1))
    upper = v*v*w*(k-1+2*excess) + v*w*w*(v-k*k)
    assert variance <= upper
    for row in windows:
        assert (L+2-w)*max(k*w-v*len(row), 0)**2 <= variance
    counts['variance_instances'] += 1
    raw = (freq[0]-k)//2 + sum(freq[d] for d in range(1, L+1))
    return raw, windows, P


def test_assignment(v, L, shape, chosen):
    raw, windows, P = shape
    R = raw - len(chosen)
    assert R >= 0
    # Each entry is (first actual mark, first index, second index, orientation).
    S = set()
    for d, (a, i, j, s) in chosen.items():
        S.update(((a, i, s), (a+s*d, j, s)))
    # Split into all signed copies. Translate by v as needed, keeping the
    # shift modulo v fixed. The actual integer coordinates remain distinct.
    groups = defaultdict(dict)
    for a, i, s in S:
        p = P[i]
        t = (a-s*p) % v
        y = s*(a-t)
        assert groups[s, t].get(y, i) == i
        groups[s, t][y] = i
    N = len(S)
    c = len({s for a, i, s in S})
    assert c in (1, 2)
    counts['assignments'] += 1
    for (sign, t), present in groups.items():
        starts = {y-offset for y in present for offset in range(L+1)}
        for start in starts:
            base = start % v
            shift = start-base
            have, absent = [], []
            for i, y in windows[base]:
                p = y+shift
                (have if present.get(p) == i else absent).append((i, p))
            b = len(have)
            assert b and b*len(absent) <= c*(N-b)+R
            counts['nonempty_windows'] += 1
            if b == 1 or not absent:
                continue
            served = Counter()
            unused = 0
            for (i, p), (j, q) in product(absent, have):
                entry = chosen.get(abs(p-q))
                if entry is None or entry[1:3] != ((i, j) if p < q else (j, i)):
                    unused += 1
                    continue
                a, _, _, s = entry
                mark = a + s*max(p-q, 0)
                record = (mark, i, s)
                assert record in S and (s != sign or mark != t+s*p)
                served[record] += 1
                assert served[record] <= (1 if s == sign else 2)
            assert unused <= R
            counts['double_use'] += sum(m == 2 for m in served.values())


def all_signs():
    for v in range(2, 6):
        for L in range(1, v):
            for P in normalized(v-1):
                shape = geometry(P, v, L)
                for _, run, pairs in inputs(7, L):
                    if run != L:
                        continue
                    options = []
                    for d, (x, y) in pairs.items():
                        fits = [(a, i, j, s) for i, p in enumerate(P)
                                for j, q in enumerate(P) if (q-p) % v == d
                                for a, s in ((x, 1), (y, -1))]
                        options.append([None] + fits)
                    for case in product(*options):
                        selected = {d: r for d, r in enumerate(case, 1) if r is not None}
                        if selected:
                            test_assignment(v, L, shape, selected)


def all_periods():
    for A, L, pairs in inputs(10, 10):
        chosen = {d: (x, A.index(x), A.index(y), 1) for d, (x, y) in pairs.items()}
        for v in range(L+1, 21):
            P = tuple(x % v for x in A)
            shape = geometry(P, v, L)
            direct = sum(abs(y-x-h*v) <= L for x, y in combinations(A, 2)
                         for h in range(1, (A[-1]+L)//v+1))
            assert direct == shape[0]-L
            counts['period_checks'] += 1
            counts['repeated_positions'] += len(P) != len(set(P))
            test_assignment(v, L, shape, chosen)


if __name__ == "__main__":
    all_signs()
    all_periods()
    for v in range(2, 13):
        for P in normalized(v-1):
            for L in range(1, v):
                geometry(P, v, L)
    assert counts['double_use'] > 0 and counts['repeated_positions'] > 0
    print("Cyclic labels and period identity passed.", dict(sorted(counts.items())))
