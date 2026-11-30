"""Exact finite certificates for several anonymous panels with d labels, h honest, k extra."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import factorial


def hist(word, d):
    return tuple(word.count(i) for i in range(d))


def histograms(n, d):
    if d == 1:
        yield (n,)
    else:
        for first in range(n + 1):
            for tail in histograms(n - first, d - 1):
                yield (first,) + tail


def project(u, t):
    z = sorted((t * a for a in u), reverse=True)
    offset = max((sum(z[:j]) - 1) / j for j in range(1, len(z) + 1))
    return tuple(max(Q(0), t * a - offset) for a in u)


def adjust(observed, h):
    excess = max(0, max(observed) - h)
    if not excess:
        return observed
    spread = Q(excess, len(observed) - 1)
    return tuple(h if a > h else a + spread for a in observed)


def midpoint_latin(d):
    n = d if d % 2 else d - 1
    half = pow(2, -1, n)
    square = [[(a + b) * half % n for b in range(n)] for a in range(n)]
    if d != n:
        # Prolong on the transversal (i,i+1) while preserving idempotence.
        last_row = [None] * n + [n]
        for a, row in enumerate(square):
            b = (a + 1) % n
            old = row[b]
            row[b] = n
            row.append(old)
            last_row[b] = old
        square.append(last_row)
    labels = set(range(d))
    assert all(set(row) == labels for row in square)
    assert all(set(col) == labels for col in zip(*square))
    assert all(square[i][i] == i for i in labels)
    return square


def low_atoms(d, h, k, shift):
    for r in range(d):
        for y in range(d):
            honest = (r, (r+1) % d, (r+2) % d, (r+y+shift) % d) + (r,) * (h-4)
            assert len(set(honest)) >= 3
            yield y, honest, (r,) * k


def consensus_atoms(d, h, k):
    for a, b in permutations(range(d), 2):
        yield a, (a,) * h, (b,) * k


def split_atoms(d, h, k, targets):
    for a, b in permutations(range(d), 2):
        for small in combinations(range(h), k):
            honest = tuple(b if j in small else a for j in range(h))
            assert len(set(honest)) == 2
            yield targets[a][b], honest, (a,) * k


def branch_joint(atoms, d, h, accuracy):
    """Check the oracle and every named honest marginal before retaining the joint."""
    prior, marginal, joint = Counter(), Counter(), Counter()
    decoding = {}
    n = 0
    for state, honest, extra in atoms:
        n += 1
        assert decoding.setdefault(honest, state) == state
        prior[state] += 1
        for j, x in enumerate(honest):
            marginal[j, state, x] += 1
        joint[hist(honest + extra, d), state] += 1
    for y in range(d):
        assert prior[y] * d == n
        for j in range(h):
            for x in range(d):
                p = accuracy if x == y else (1 - accuracy) / (d - 1)
                assert marginal[j, y, x] == prior[y] * p
    return {key: Q(v, n) for key, v in joint.items()}


def weighted_joint(terms):
    result = defaultdict(Q)
    for weight, joint in terms:
        assert 0 <= weight <= 1
        if weight:
            for key, prob in joint.items():
                result[key] += weight * prob
    assert sum(result.values()) == 1
    return result


def build_branches(d, h, k):
    low = weighted_joint((Q(1, d), branch_joint(low_atoms(d, h, k, b), d, h, Q(1, d)))
                         for b in range(d))
    consensus = branch_joint(consensus_atoms(d, h, k), d, h, Q(1))
    minority = [list(range(d)) for _ in range(d)]
    split_s = branch_joint(split_atoms(d, h, k, minority), d, h, Q(k, h))
    square = midpoint_latin(d)
    # Distinct permutations can induce the same relabelled Latin square.
    conjugates = Counter()
    for perm in permutations(range(d)):
        target = [[None] * d for _ in range(d)]
        for a, b in permutations(range(d), 2):
            target[perm[a]][perm[b]] = perm[square[a][b]]
        conjugates[tuple(tuple(row) for row in target)] += 1
    split_t = weighted_joint(
        (Q(mult, factorial(d)), branch_joint(split_atoms(d, h, k, target), d, h, Q(0)))
        for target, mult in conjugates.items()
    )
    return low, consensus, split_s, split_t


def run_panel(d, h, k):
    assert d >= 3 and h >= 4 and h > 2 * k and h >= (d-1) * k and k >= 1
    g = (h, k) + (0,) * (d-2)
    m = Q(h+k, d)
    variance = h*h + k*k - d * m*m
    start, q0, q1 = Q(1, d), m/h, Q(h*h + k*k, h*(h+k))
    points = [start, (start+q0)/2, q0, (q0+q1)/2, q1, (q1+1)/2, Q(1)]
    low, consensus, split_s, split_t = build_branches(d, h, k)
    cases = 0
    for q in points:
        anchor = max(q, q0)
        s = (h * anchor - k) / (h-k)
        alpha = min(Q(1), (q-start)/(q0-start))
        if q <= q0:
            t = Q(0)
        elif q <= q1:
            t = (h*q-m)/variance
        else:
            t = (2*s-1)/(h-k)
        p = project(g, t)
        value = 1 - sum(x*x for x in p)
        if q <= q0:
            assert value == 1 - Q(1, d)
        elif q <= q1:
            assert value == 1 - Q(1, d) - (h*q - m)**2 / variance
        else:
            assert value == 2*s*(1-s)
        assert t * (sum(x*y for x, y in zip(p, g)) - h*q) == 0
        bounds = {}
        for honest in histograms(h, d):
            for extra in histograms(k, d):
                observed = tuple(x+y for x, y in zip(honest, extra))
                if observed not in bounds:
                    u = adjust(observed, h)
                    assert sum(u) == h+k and max(u) <= h
                    f = project(u, t)
                    assert min(f) >= 0 and sum(f) == 1
                    sq = sum(x*x for x in f)
                    for y in range(d):
                        assert 1 + sq - 2*f[y] + 2*t*u[y] <= value + 2*t*h*q
                    bounds[observed] = u
                for y in range(d):
                    assert honest[y] <= bounds[observed][y]
                    cases += 1
        # Each mixture of ordered branches has a perfect oracle since the honest
        # support has >=3 labels, one label, or two labels, respectively.
        assert (1-alpha)*start + alpha*(s + (1-s)*Q(k,h)) == q
        assert (1-alpha)*start + alpha*anchor == q
        weight = p[1]/(1-s) if anchor < q1 else Q(1)
        joint = weighted_joint([
            (1-alpha, low),
            (alpha*(weight*s + (1-weight)*anchor), consensus),
            (alpha*weight*(1-s), split_s),
            (alpha*(1-weight)*(1-anchor), split_t),
        ])
        assert 0 <= weight <= 1
        marginal = defaultdict(Q)
        for (obs, y), mass in joint.items():
            marginal[obs] += mass
        risk = Q(0)
        for obs, mass in marginal.items():
            posterior = tuple(joint.get((obs, y), 0)/mass for y in range(d))
            assert posterior == project(adjust(obs, h), t)
            risk += mass * (1 - sum(x*x for x in posterior))
        assert risk == value
    print(f"d={d}, h={h}, k={k}: {cases} cases; q = " + ", ".join(map(str, points)))
    return cases


if __name__ == "__main__":
    panels = [(3, 4, 1), (3, 5, 2), (4, 4, 1), (4, 6, 2), (5, 4, 1)]
    total = sum(run_panel(*panel) for panel in panels)
    print(f"Verified upper bound, witness marginals and oracle, posteriors and risk: {total} cases.")
