"""Full pooled cost curve, without relying on the price-based search."""
from fractions import Fraction
from itertools import chain
import subprocess

from experiments.shared_audit.reference import require


def solve(binary, rows):
    lines = [str(len(rows))] + [' '.join(map(str, (len(row), *chain.from_iterable(row))))
                               for row in rows]
    p = subprocess.run([binary], input='\n'.join(lines) + '\n', text=True,
                       capture_output=True, check=True)
    result = []
    for entry in p.stdout.splitlines():
        i, w, count = entry.split()
        require(int(i) == len(result), 'budget order')
        result.append(None if w == '-1' else (int(w), None if count == '*' else int(count)))
    require(len(result) == 1 + sum(row[-1][0] for row in rows), 'incomplete table')
    return result


def premiums(binary, direct, rows):
    """The best ratio with no aggregate limit binds above 'required'."""
    floor = max(Fraction(row[-1][1], d) for row, d in zip(rows, direct, strict=True))
    options = [[(q, w) for q, w in row if w*floor.denominator <= d*floor.numerator]
               for row, d in zip(rows, direct)]
    base = solve(binary, rows)
    limited = solve(binary, options)
    start = sum(row[0][0] for row in options)
    require(base[0] and all(x is None for x in limited[:start])
            and all(limited[start:]), 'incorrect feasibility threshold')
    premium = [None if y is None else y[0] - x[0] for x, y in zip(base, limited, strict=True)]
    require(premium[-1] == 0 and min(premium[start:]) == 0, 'negative premium')
    return dict(floor=[floor.numerator, floor.denominator], required=start,
                premium=premium, first_zero=premium.index(0),
                last_positive=max((i for i, v in enumerate(premium) if v), default=None),
                unconstrained=[x[0] for x in base],
                total_counts=[x[1] for x in base],
                floor_counts=[None if y is None else y[1] for y in limited])


def _short_range(rows, position, base, length):
    """Resolve the slack allowances before the next strict ratio improvement."""
    if length == 1:
        return [(base, 1)]
    best = {0: (base, 1)}
    for row, i in zip(rows, position):
        q, w = row[i]
        if i + 1 == len(row) or row[i+1][0] - q >= length:
            continue
        fresh = best.copy()
        for a, b in row[i+1:]:
            if a - q >= length:
                break
            for used, (total, count) in best.items():
                j = used + a - q
                if j < length:
                    value = total + b - w
                    if j not in fresh or fresh[j][0] > value:
                        fresh[j] = (value, count)
                    elif fresh[j][0] == value:
                        fresh[j] = (value, count + fresh[j][1])
        best = fresh
    value, count = base, 0
    group = []
    for j in range(length):
        if j in best:
            x, c = best[j]
            if x < value:
                value, count = x, c
            elif x == value:
                count += c
        group.append((value, count))
    return group


def priority(binary, direct, rows, *, full_table=None):
    """Minimize maximum relative length, then total length, at every allowance.

    A ratio R is feasible when the least prices reaching it fit. Strictly
    improving on it first requires the jumps at every point with ratio R.
    """
    floor = max(Fraction(row[-1][1], d) for row, d in zip(rows, direct, strict=True))
    events = {}
    for i, (row, d) in enumerate(zip(rows, direct)):
        require(row and row[0][0] == 0, 'missing zero price')
        for j, ((q, w), (a, b)) in enumerate(zip(row, row[1:])):
            ratio = Fraction(w, d)
            if ratio <= floor:
                break
            events.setdefault(ratio, []).append((i, j, a - q, b - w))
    position = [0] * len(rows)
    total = sum(row[0][1] for row in rows)
    panel = []
    for ratio in sorted(events, reverse=True):
        updates = events[ratio]
        width = sum(u[2] for u in updates)
        panel.extend((ratio, w, n) for w, n in _short_range(rows, position, total, width))
        for i, j, _, change in updates:
            require(position[i] == j, 'nonconsecutive event')
            position[i] += 1
            total += change
    data = premiums(binary, direct, rows) if full_table is None else full_table
    require(len(panel) == data['required'] and floor == Fraction(*data['floor']),
            'wrong ratio floor')
    for k in range(len(panel), len(data['unconstrained'])):
        cost = data['unconstrained'][k] + data['premium'][k]
        panel.append((floor, cost, data['floor_counts'][k]))
    require(all((a, w) >= (b, d) for (a, w, _), (b, d, _) in zip(panel, panel[1:])),
            'extra budget worsened the primary objective')
    return panel
