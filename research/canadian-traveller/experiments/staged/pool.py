"""Allocate integer allowances to a panel of single requests."""
from fractions import Fraction

from experiments.shared_audit.reference import require


def validate(curves, budget):
    require(type(budget) is int and budget >= 0, 'expected a nonnegative integer cap')
    require(curves, 'missing curves')
    for row in curves:
        require(row and all(type(q) is int and q >= 0 and type(d) is int and d > 0
                            for q, d in row), 'invalid alternatives')
        require(all(q < s and d > w for (q, d), (s, w) in zip(row, row[1:])),
                'expected a strict frontier')
    require(sum(row[0][0] for row in curves) <= budget, 'infeasible pooled allowance')


def restrict(curves, direct, limit):
    return [[(q, w) for q, w in row if w * limit.denominator <= d * limit.numerator]
            for row, d in zip(curves, direct, strict=True)]


def fair_limit(curves, direct, budget):
    """Smallest attainable maximum ratio of clear length to direct length."""
    validate(curves, budget)
    require(len(direct) == len(curves) and all(type(d) is int and d > 0 for d in direct),
            'incorrect direct lengths')
    thresholds = sorted({Fraction(w, d) for row, d in zip(curves, direct)
                         for _, w in row})

    def works(limit):
        total = 0
        for row, d in zip(curves, direct):
            for q, w in row:
                if w * limit.denominator <= d * limit.numerator:
                    total += q
                    break
            else:
                return False
            if total > budget:
                return False
        return True

    left, right = -1, len(thresholds) - 1
    while left + 1 < right:
        mid = (left + right) // 2
        if works(thresholds[mid]):
            right = mid
        else:
            left = mid
    return thresholds[right]


def price(curves, budget):
    """Supporting slope of the relaxation allowing fractional purchases."""
    jumps = []
    remaining = budget
    for row in curves:
        remaining -= row[0][0]
        hull = []
        for q, d in row:
            while len(hull) > 1:
                a, x = hull[-2]
                b, y = hull[-1]
                if (x - y) * (q - b) > (y - d) * (b - a):
                    break
                hull.pop()
            hull.append((q, d))
        for (a, x), (b, y) in zip(hull, hull[1:]):
            jumps.append((Fraction(x - y, b - a), b - a))
    for rate, size in sorted(jumps, reverse=True):
        remaining -= size
        if remaining <= 0:
            return rate
    return Fraction(0)


def search(groups, left, p, limit):
    """Minimize scaled gap if any solution with gap at most limit exists."""
    active = []
    for i, group in enumerate(groups):
        choices = [(q, r) for q, r in group if r <= limit]
        # Every group includes the preferred point (0, 0).
        if len(choices) > 1:
            active.append((i, choices))
    low = sum(c[0][0] for _, c in active)
    high = sum(c[-1][0] for _, c in active)
    states = {0: (0, None)}
    for index, options in active:
        low -= options[0][0]
        high -= options[-1][0]
        fresh = {}
        for used, (value, prev) in states.items():
            for q, penalty in options:
                nxt, total = used + q, value + penalty
                if nxt + low > left:
                    break
                if total + p * max(0, left - nxt - high) > limit:
                    continue
                if nxt in fresh and fresh[nxt][0] <= total:
                    continue
                trace = (index, q, prev) if q else prev
                fresh[nxt] = (total, trace)
        states = fresh
        if not states:
            return None
    best = None
    for used, (penalty, trace) in states.items():
        gap = penalty + p * (left - used)
        if used <= left and gap <= limit and (best is None or gap < best[0]):
            best = (gap, trace)
    return best


def optimize(curves, budget):
    """Minimize total integer distance. Return the schedule and a price proof."""
    validate(curves, budget)
    ratio = price(curves, budget)
    p, t = ratio.numerator, ratio.denominator
    groups, preferred = [], []
    for row in curves:
        val, base = min((q * p + t * d, q) for q, d in row)
        groups.append([(q - base, q * p + t * d - val) for q, d in row])
        preferred.append(base)
    left = budget - sum(preferred)
    require(left >= 0, 'bad marginal rate')
    upper = left * p
    cap = 0
    while True:
        result = search(groups, left, p, cap)
        if result is not None:
            break
        require(cap < upper, 'baseline missing')
        cap = min(upper, max(1, 2 * cap))
    gap, trace = result
    while trace is not None:
        index, q, trace = trace
        preferred[index] += q
    total = sum(dict(row)[q] for row, q in zip(curves, preferred, strict=True))
    return dict(choices=preferred, distance=total, paid=sum(preferred),
                rate=[p, t], gap=gap)
