"""Exact scale certificates for singleton supports in [a,2a)."""
from collections import Counter
from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations_with_replacement
import json


def prefixes():
    todo = [(0, 1)]
    kept = []
    while todo:
        t = todo.pop()
        kept.append(t)
        for v in range(t[-1] + 1, 2 * t[-1] + 2):
            u = t + (v,)
            pairs = Counter(x + y for x, y in combinations_with_replacement(u, 2))
            if max(pairs.values()) > 2:
                continue
            one = [q for q, n in pairs.items() if n == 1 and q <= v]
            if max(Counter(x + q for x in u for q in one).values()) <= 2:
                todo.append(u)
    return sorted(kept, key=lambda t: (len(t), t))


def plus(x, y):
    return (x[0] + y[0], x[1] + y[1]) if isinstance(x, tuple) else x + y


def reconstruct(labels):
    """Use positive marks only. The pair with zero supplies the membership bit."""
    counts = dict.fromkeys(labels, 0)
    pending = sorted(labels)
    marks = []
    while pending:
        v = heappop(pending)
        n = counts[v]
        if n > 2 or (v in labels and n > 1):
            return 'conflict', v, len(marks)
        if n != (0 if v in labels else 1):
            continue
        for earlier in [*marks, v]:
            w = plus(earlier, v)
            if w not in counts:
                counts[w] = 0
                heappush(pending, w)
            counts[w] += 1
        marks.append(v)
        if len(marks) > 5000:
            raise RuntimeError('unresolved branch')
    return 'finite', None, len(marks)


def certify(t, terminal):
    m = max(t)
    labels = {(1, v) for v in t}
    if terminal:
        labels.add((2, -1))
    state, collision, marks = reconstruct(labels)
    assert state == 'conflict'
    d = collision[0]
    # Every target through the generic collision projects to at most 2*d*s.
    # An expression at its projected value has at most 2*d original labels.
    # Its degree is at most 4*d, and its offset is in [-2*d,2*d*m].
    numer_bound = 2 * d * (m + 1)
    denom_bound = 4 * d
    exceptions = {
        Fraction(n, den)
        for den in range(1, denom_bound + 1)
        for n in range(m * den + 1, numer_bound + 1)
    }
    counts = Counter()
    max_failure_scaled = Fraction()
    max_marks = 0
    for s in sorted(exceptions):
        q, p = s.denominator, s.numerator
        exact = {p * j + q * k for j, k in labels}
        if len(exact) < 5 or len(exact) < len(labels):
            counts['coincident or too few'] += 1
            continue
        status, failure, count = reconstruct(exact)
        counts[status] += 1
        max_marks = max(max_marks, count)
        if status == 'conflict':
            max_failure_scaled = max(max_failure_scaled, Fraction(failure, q))
        else:
            raise AssertionError((t, terminal, s, status))
    return dict(offsets=t, terminal=terminal, generic_conflict=collision,
                generic_marks=marks, numerator_bound=numer_bound, denominator_bound=denom_bound,
                scales=len(exceptions), outcomes=counts, max_marks=max_marks,
                largest_failure_in_gap_units=str(max_failure_scaled))


if __name__ == '__main__':
    trees = prefixes()
    rows = [certify(t, last) for t in trees for last in (False, True)
            if len(t) + int(last) >= 5]
    print(json.dumps(dict(prefixes=trees, families=rows,
                          total_exact_conflicts=sum(r['outcomes']['conflict'] for r in rows)),
                     indent=2))
