"""Exact piecewise-linear checks for the mass-region and rational examples."""
from fractions import Fraction as F
from itertools import product
import json

ZERO = F(0)
ONE = F(1)


def nonnegative(rational, radical):
    """Test rational + radical * sqrt(2) >= 0 without floating point."""
    if rational >= 0 and radical >= 0:
        return True
    if rational < 0 and radical <= 0:
        return False
    if rational >= 0:
        return rational**2 >= 2 * radical**2
    return 2 * radical**2 >= rational**2


def overlap(left, right):
    return max(ZERO, min(left[1], right[1]) - max(left[0], right[0]))


def corr(left, right, shift):
    return overlap(left, (right[0] - shift, right[1] - shift))


def conv(left, right, value):
    return overlap(left, (value - right[1], value - right[0]))


def points(ends, sign):
    knots = sorted({x + sign * y for x, y in product(ends, repeat=2)})
    return sorted(set(knots) | {(a + b) / 2 for a, b in zip(knots, knots[1:])})


def check_width(width):
    core, out = (ZERO, width), (width, ONE)
    ends = [ZERO, width, ONE]
    diffs, sums = points(ends, -1), points(ends, 1)
    for t in diffs:
        rational = corr(core, core, t) + corr(out, out, t)
        radical = corr(core, out, t) + corr(out, core, t)
        assert nonnegative(1 - rational, -radical)
    for t in sums:
        rational = 2 * conv(core, core, t) + conv(out, out, t)
        radical = conv(core, out, t) + conv(out, core, t)
        assert nonnegative(2 - rational, -radical)
    # Difference of the claimed global maximum and the boundary quadratic.
    twice_product = 2 * width * (1 - width)
    assert nonnegative(-F(1, 2) + twice_product, F(1, 2) - twice_product)
    assert (twice_product == F(1, 2)) == (width == F(1, 2))
    return len(diffs), len(sums)


def rational_case():
    core = (ZERO, F(1, 2))
    out = (F(1, 2), ONE)
    a = F(4, 3)
    knots = [F(i, 2) for i in range(5)]
    diff = [a*a/2 * corr(core, core, h) + corr(out, out, h)
            + a * (corr(core, out, h) + corr(out, core, h)) for h in knots[:3]]
    sums = [a*a * conv(core, core, x) + conv(out, out, x)
            + a * (conv(core, out, x) + conv(out, core, x)) for x in knots]
    assert diff == [F(17,18), F(2,3), 0]
    assert sums == [0,F(8,9),F(4,3),F(1,2),0]
    p, u = a/2, F(1,2)
    assert p*p/2 + 2*p*u + u*u == F(41,36)
    assert (p+u)**2 > F(4,3)
    return dict(diff_values=list(map(str, diff)), sum_values=list(map(str, sums)),
                p=str(p), u=str(u), total=str(p+u), scalar="41/36")


widths = sorted({F(a,b) for b in range(1,41) for a in range(b+1)})
rows = [check_width(w) for w in widths]
print(json.dumps(dict(distinct_widths=len(widths), maximum_denominator=40,
                      difference_evaluations=sum(x for x,y in rows),
                      sum_evaluations=sum(y for x,y in rows),
                      rational_example=rational_case()), indent=2))
