"""Rational public-pair check with perspective integrals and column interpolation."""

from bisect import bisect_left, bisect_right
from functools import lru_cache
from itertools import accumulate
from math import ceil
from fractions import Fraction as Q

from .params import require, C0, MESH, MODES, N, P, QTAIL, T0, X, Z, mode_checks, upward
from .static import ELL, Price

WEIGHTS = (
    9022,
    8944,
    8863,
    8783,
    8703,
    8624,
    8547,
    8469,
    8384,
    8298,
    8212,
    8124,
    8040,
    7951,
    7869,
    7781,
    7700,
    7613,
    7530,
    7447,
    7362,
    7282,
    7197,
    7118,
    7033,
    6954,
    6871,
    6792,
    6711,
    6630,
    6553,
    6471,
    6395,
    6313,
    6238,
    6156,
    6083,
    6002,
    5928,
    5850,
    5773,
    5698,
    6735,
    7193,
    7094,
    7021,
    6928,
    6846,
    6765,
    6674,
    6601,
    6505,
    6443,
    6334,
    6280,
    6166,
    6102,
    5994,
    5927,
    5829,
    5732,
    5576,
    5416,
    5259,
    5091,
    4948,
    4766,
    4638,
    4453,
    4326,
    4149,
    4019,
    3854,
    3714,
    3559,
    3415,
    3264,
    3116,
    2978,
    2892,
    2857,
    2785,
    2691,
    2525,
    2392,
    2237,
    2096,
    1949,
    1800,
    1663,
    1507,
    1379,
    1217,
    1098,
    936,
    814,
    653,
    530,
    373,
    247,
    385,
    845,
    623,
    366,
    122,
)
BETA = Q(13892500, N)
PHASE = Q(14341212, N)
RESTART = Q(1890998, N)
THRESHOLDS = [Q(7393 + 15 * i, 10000) for i in range(len(WEIGHTS))]
PROBS = [Q(n, N) for n in WEIGHTS]
CUM = list(accumulate(PROBS, initial=Q(0)))
RATES = list(accumulate([w / a for w, a in zip(PROBS, THRESHOLDS)], initial=Q(0)))
SWITCH = CUM[-1]
SCALE = 10**14


def header():
    require(
        len(WEIGHTS) == 105 and min(WEIGHTS) > 0, "len(WEIGHTS)==105 and min(WEIGHTS)>0"
    )
    require(
        PHASE + RESTART + SWITCH == 1 and P < THRESHOLDS[0] < THRESHOLDS[-1] < 1,
        "PHASE+RESTART+SWITCH==1 and P<THRESHOLDS[0]<THRESHOLDS[-1]<1",
    )
    require(X < P * THRESHOLDS[0] and X < P - QTAIL, "X<P*THRESHOLDS[0] and X<P-QTAIL")
    require(
        PHASE * (3 * BETA / 2 - 1) > RESTART + SWITCH / (P - QTAIL),
        "PHASE*(3*BETA/2-1)>RESTART+SWITCH/(P-QTAIL)",
    )
    return [mode_checks(cfg, BETA) for cfg in MODES]


def dynamic(u, w):
    if w == 0:
        return Q(0)
    # Below u give c0*u/a except on c0*u/w < a <= p*u/w, where w applies.
    left = bisect_left(THRESHOLDS, u)
    low = min(left, bisect_right(THRESHOLDS, C0 * u / w))
    high = min(left, bisect_right(THRESHOLDS, P * u / w))
    right = bisect_left(THRESHOLDS, u / P)
    val = C0 * u * (RATES[left] - RATES[high] + RATES[low])
    val += w * (CUM[high] - CUM[low])
    val += u * (RATES[right] - RATES[left]) + CUM[-1] - CUM[right]
    return val


def direct(u, w):
    if w == 0:
        return Q(0)
    result = Q(0)
    for prob, a in zip(PROBS, THRESHOLDS):
        if u <= P * a:
            term = 1
        elif u <= a:
            term = u / a
        elif w * a <= P * u:
            term = max(C0 * u / a, w)
        else:
            term = C0 * u / a
        result += prob * term
    return result


def vertices(breaks, mesh):
    """Rectangular grid, isolated zeros and both types of ray intersections."""
    for u in breaks:
        yield u, Q(0)
        for w in mesh:
            yield u, w
        for a in THRESHOLDS:
            if u >= a:
                yield u, P * u / a
    for w in mesh:
        for a in THRESHOLDS:
            if a * w <= P:
                yield a * w / P, w


def endpoint_bounds(price, xl, xh):
    """Columns over xl,xh including the clipped triangular cap."""

    def bounds(yl, yh):
        vertices = price.bounds(xl, xh, yl, yh)
        require(
            all(x in (xl, xh) for _, x, _ in vertices),
            "all(x in (xl,xh) for _,x,_ in vertices)",
        )
        return tuple(max(v for v, x, _ in vertices if x == k) for k in (xl, xh))

    left, right = bounds(xl, xh)
    ranges = [(xh, Q(1))] if xh >= T0 else [(xh, T0), (T0, Q(1))]
    todo = [(*bounds(lo, hi), lo, hi, 0) for lo, hi in ranges]
    count = 1 + len(todo)
    while todo:
        i = max(
            range(len(todo)), key=lambda j: max(todo[j][0] - left, todo[j][1] - right)
        )
        lo, hi, yl, yh, level = todo.pop(i)
        if lo <= left and hi <= right:
            continue
        if level >= 9 or yh - yl < Q(".0002"):
            left = max(left, lo)
            right = max(right, hi)
            continue
        mid = (yl + yh) / 2
        todo.extend(
            [(*bounds(a, b), a, b, level + 1) for a, b in ((yl, mid), (mid, yh))]
        )
        count += 2
    return ceil(SCALE * PHASE * left), ceil(SCALE * PHASE * right), count


def check(cells=320, *, every=False):
    """Bound every price pair on the stated mesh, with both finite-bit fees."""
    require(
        type(cells) is int and cells in (192, 320),
        "supported mesh sizes are 192 and 320",
    )
    modes = header()
    price = Price(BETA)
    grid = sorted({T0, *(P + QTAIL * i / cells for i in range(cells + 1))})
    cuts = sorted({Q(0), X, *grid, *THRESHOLDS, *(P * a for a in THRESHOLDS)})
    nodes = [0] * len(grid)
    boxes = 0
    for i, (xl, xh) in enumerate(zip(grid, grid[1:])):
        upl, uph, n = endpoint_bounds(price, xl, xh)
        boxes += n
        nodes[i] = max(nodes[i], upl)
        nodes[i + 1] = max(nodes[i + 1], uph)

    @lru_cache(None)
    def static(t):
        if not t:
            return PHASE * BETA * Z * QTAIL / (P * ELL)
        if t <= P:
            return Q(nodes[0], SCALE)
        i = bisect_left(grid, t)
        share = (t - grid[i - 1]) / (grid[i] - grid[i - 1])
        return (nodes[i - 1] + share * (nodes[i] - nodes[i - 1])) / SCALE

    @lru_cache(None)
    def first(u):
        return static(u) + (RESTART + SWITCH) * u

    @lru_cache(None)
    def second(w):
        return static(w) + RESTART * w

    winner = (Q(0),)
    for i, (u, w) in enumerate(vertices(cuts, grid), start=1):
        tail = dynamic(u, w)
        if every or i % 331 == 1:
            require(tail == direct(u, w), "tail==direct(u,w)")
        value = first(u) + second(w) + tail
        winner = max(winner, (value, u, w))
    require(
        dynamic(*winner[1:]) == direct(*winner[1:]),
        "dynamic(*winner[1:])==direct(*winner[1:])",
    )
    fee = 2 * PHASE / MESH + 2 * SWITCH / 2**32
    coefficient = winner[0] + fee
    additive = (
        PHASE * (QTAIL / (P * ELL) + 2 * QTAIL / (P * MESH)) + RESTART + SWITCH / P
    )
    target = Q("1.632943") if cells == 320 else Q("1.632949")
    require(
        coefficient < target and additive < Q("1.154825"),
        "coefficient<target and additive<Q('1.154825')",
    )
    return {
        "modes": modes,
        "mesh": cells,
        "columns": len(grid),
        "boxes": boxes,
        "vertices": i,
        "at": list(map(str, winner[1:])),
        "fee_upper": upward(fee),
        "total_upper": upward(coefficient),
        "additive_upper": upward(additive),
        "variation_upper": upward(price.variation),
        "coefficient": str(target),
    }
