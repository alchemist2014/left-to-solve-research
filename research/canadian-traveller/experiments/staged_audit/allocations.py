"""Certify integer allocations without importing the optimizer."""
from fractions import Fraction

from experiments.shared_audit.reference import require


def _choices(curves, budget, proof):
    require(curves and type(budget) is int and budget >= 0, 'bad cap')
    require(type(proof) is dict and set(proof) == {'rate', 'choices', 'distance', 'paid', 'gap'},
            'wrong allocation fields')
    take = proof['choices']
    require(type(take) is list and len(take) == len(curves), 'wrong request count')
    require(all(type(proof[f]) is int for f in ('distance', 'paid', 'gap')), 'invalid totals')
    costs = []
    for price, row in zip(take, curves):
        require(type(price) is int and row, 'invalid price or alternatives')
        previous, last = -1, None
        for q, d in row:
            require(type(q) is int and type(d) is int and d > 0 and q > previous
                    and (last is None or d < last), 'malformed curve')
            previous, last = q, d
        lookup = dict(row)
        require(price in lookup, 'unknown price')
        costs.append(lookup[price])
    require(sum(take) == proof['paid'] <= budget and sum(costs) == proof['distance'],
            'bad declared totals')
    return costs


def check_allocation(curves, budget, proof):
    """Check primal choices. Use a fresh DP to exclude strictly smaller gaps."""
    _choices(curves, budget, proof)
    rate = proof['rate']
    require(type(rate) is list and len(rate) == 2 and all(type(z) is int for z in rate),
            'malformed rate')
    p, t = rate
    require(p >= 0 and t > 0, 'invalid rate')
    minima = [min(t*d + p*q for q, d in row) for row in curves]
    gap = t*proof['distance'] + p*budget - sum(minima)
    require(gap >= 0 and gap == proof['gap'], 'bad scaled gap')
    if gap == 0:
        return 0

    # Every point in a better allocation must incur penalty strictly below
    # the reported gap. Subtract the forced choices, each of penalty zero.
    remaining = budget
    free = []
    for row, m in zip(curves, minima):
        group = [(q, t*d + p*q - m) for q, d in row if t*d + p*q - m < gap]
        if len(group) == 1:
            remaining -= group[0][0]
        else:
            free.append(group)
    # If even the forced zero-penalty choices overspend, the restricted
    # improvement problem is infeasible, including when free is empty.
    costs = {0: 0} if remaining >= 0 else {}
    for group in free:
        step = {}
        for i, v in costs.items():
            for q, r in group:
                if i + q <= remaining and v + r < step.get(i + q, gap):
                    step[i + q] = v + r
        costs = step
    require(all(r + p*(remaining - q) >= gap for q, r in costs.items()),
            'allocation is suboptimal')
    return len(free)


def check_minimax(curves, direct, budget, proof):
    """Rule out any smaller maximum, then certify total distance under that roof."""
    require(len(direct) == len(curves) and all(type(v) is int and v > 0 for v in direct),
            'invalid direct lengths')
    actual = _choices(curves, budget, proof)
    limit = max(Fraction(w, d) for w, d in zip(actual, direct))
    allowed, strict = [], []
    for row, d in zip(curves, direct):
        options = [(q, w) for q, w in row if w * limit.denominator <= d * limit.numerator]
        allowed.append(options)
        strict.append(next((q for q, w in options
                            if w * limit.denominator < d * limit.numerator), budget + 1))
    require(sum(strict) > budget, 'a strictly smaller maximum is feasible')
    return check_allocation(allowed, budget, proof)


def ties(curves, direct, budget, proof):
    """Count all optimum price vectors and bound their worst ratios exactly.

    Curves consist of breakpoints only. Different paths at one point are not
    counted separately. Call on the restricted curves for the second objective.
    """
    check_allocation(curves, budget, proof)
    require(len(direct) == len(curves) and all(type(d) is int and d > 0 for d in direct),
            'bad direct costs')
    p, t = proof['rate']
    fee = proof['gap']
    used = fixed = 0
    floor = Fraction(0)
    groups = []
    for row, d in zip(curves, direct):
        best = min(p*q + t*w for q, w in row)
        choices = [(q, w, Fraction(w, d)) for q, w in row if p*q + t*w <= best + fee]
        if len(choices) == 1:
            q, w, ratio = choices[0]
            used += q
            fixed += w
            floor = max(floor, ratio)
        else:
            groups.append(choices)

    # For a given partial spend, a nonminimum partial distance cannot occur
    # in an optimum. Counts add on ties. Both extrema propagate by max.
    dp = {used: (fixed, 1, floor, floor)}
    for group in groups:
        after = {}
        for cost, (length, count, low, high) in dp.items():
            for q, w, ratio in group:
                if cost + q > budget:
                    break
                item = length + w, count, max(ratio, low), max(ratio, high)
                old = after.get(cost + q)
                if old is None or old[0] > item[0]:
                    after[cost + q] = item
                elif old[0] == item[0]:
                    after[cost + q] = (item[0], old[1] + count, min(old[2], item[2]),
                                       max(old[3], item[3]))
        dp = after
    require(dp and min(r[0] for r in dp.values()) == proof['distance'], 'lost optimum')
    winners = [r for r in dp.values() if r[0] == proof['distance']]
    return sum(r[1] for r in winners), min(r[2] for r in winners), max(r[3] for r in winners)
