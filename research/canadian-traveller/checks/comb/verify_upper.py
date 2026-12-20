"""Exact policy certificate for the comb with two equal right routes.

Python 3.11+, standard library only. All signs are checked with
rational arithmetic over complete rectangles in (r, x). No solver.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json


if not __debug__:
    raise RuntimeError('Enable assertions to run the checks.')

RHO = F('3.006187')
UNIT = 10**6
MASS = 10**12


def read_policy(ticks, raw):
    """Reconstruct unconditional masses, CDF rows and first moments."""
    tau, data = raw
    assert type(tau) is int and len(ticks) == len(data)
    assert all(len(row) == 3 and all(type(a) is int for a in row) for row in data)
    rows = [[F(a, MASS) for a in row] for row in data]
    tau = F(tau, MASS)
    u, v, final_z = rows[-1]
    assert u + v == 1 and final_z == u and 0 <= tau <= v
    assert all(0 <= z <= U <= u and 0 <= C <= v for U, C, z in rows)
    assert all(a <= b and c <= d for (a, c, _), (b, d, _) in zip(rows, rows[1:]))
    # The first row describes the atom at price one.
    M, N = rows[0][:2]
    for i in range(1, len(ticks)):
        mean = (ticks[i-1] + ticks[i]) / 2
        M += mean * (rows[i][0] - rows[i-1][0])
        N += mean * (rows[i][1] - rows[i-1][1])
    return (u, v, M, N, tau), rows


def global_slacks(r, stats):
    u, v, M, N, tau = stats
    return [
        RHO - (M + (4*r+1)*v - 2*r*tau),
        RHO*r - (M + u + 2*r + tau),
        RHO - (M + N + 2*r*v),
        RHO*r - (M + r*v),
        RHO - (M + r*v),
    ]


def local_slacks(r, x, stats, row):
    u, v, M, N, tau = stats
    U, C, z = row
    return [
        RHO*x - (M + N + 2*r*v + (1+x)*(U+C) + 2*r*z),
        RHO*r - (M + r + u*x + (1+x)*U - 2*x*z),
        RHO*r - (M + r + u*x + (1+x)*U - 2*x*z + 2*u - 4*U),
        RHO*r - (M + (1+x)*U + (2*r-x)*z + 2*r*v + tau),
        RHO*x - (M + (1+x)*U + (3*r-x)*z/2 + 2*r*v + (2+x-r)*tau/2),
        RHO*x - (M + r*v + (1+3*x)*U),
    ]


def add(table, key, values):
    if key not in table:
        table[key] = values
    else:
        table[key] = [a+b for a, b in zip(table[key], values)]


def check():
    raw = json.loads(Path(__file__).with_name('upper.json').read_text())
    previous = UNIT // 2
    least = 1
    rectangles = 0
    groups = 0
    for a, b, grid, left, right in raw:
        assert all(type(y) is int for y in [a, b] + grid)
        assert a == previous and b > a
        previous = b
        assert grid[-1] == 4_800_000
        assert grid[0] == UNIT and all(l < h for l, h in zip(grid, grid[1:]))
        r = F(a, UNIT), F(b, UNIT)
        x = [F(y, UNIT) for y in grid]
        policy = read_policy(x, left), read_policy(x, right)
        # Every slack is separately affine in the supplied ratio r,
        # threshold x and full list of policy variables. Use opposite
        # corners as well, then group terms of matching powers.
        terms = {}
        for i, j in product(range(2), repeat=2):
            add(terms, i+j, global_slacks(r[i], policy[j][0]))
        assert len(terms) == 3
        groups += 5 * len(terms)
        least = min(least, *(min(t) for t in terms.values()))
        for k in range(len(x)-1):
            terms = {}
            for i, j, m, n in product(range(2), repeat=4):
                stats, rows = policy[j]
                val = local_slacks(r[i], x[k+m], stats, rows[k+n])
                add(terms, (i+j, m+n), val)
            assert len(terms) == 9
            groups += 6 * len(terms)
            least = min(least, *(min(t) for t in terms.values()))
            rectangles += 1
    assert previous == 5 * UNIT // 2 and least > 0
    return dict(ratio=str(RHO), bands=len(raw), rectangles=rectangles,
                signs_checked=groups, least_grouped_slack=str(least))


if __name__ == '__main__':
    print(json.dumps(check(), indent=2, sort_keys=True))

