"""Exact perspective-integral subdivision for the selective policy.

No optimization dependency. Arithmetic is rational, including all cut choices.
"""

from fractions import Fraction as Q
from functools import lru_cache
from math import ceil
from .params import (
    require,
    AA,
    C0,
    C1,
    MESH,
    M0,
    M1,
    MODES,
    N,
    NOUT,
    P,
    QTAIL,
    T0,
    Z,
    corrections,
    log_bracket,
    mode_checks,
    upward,
)

BETA = Q(13576438, N)
ETA = Q(1971728, N)
GAP = Q(".067")
ELL = log_bracket(1 / P)[0]
CUTOFF = (1 / Z - 1 - log_bracket(1 / Z)[0]) / 2
FINE = 10**15


def round_up(x):
    return Q(ceil(x * FINE), FINE)


@lru_cache(65536)
def logs(t):
    require(t >= 1, "t>=1")
    z = (t - 1) / (t + 1)
    z2 = z * z
    value = Q(1, 15)
    for i in range(13, 0, -2):
        value = value * z2 + Q(1, i)
    low = 2 * z * value
    high = low + 2 * z**17 / (17 * (1 - z2))
    return low, high


def integral(z, x, y):
    """Upper bound for the integral of (1-z/s)_+ on x <= s <= y."""
    require(0 <= x <= y and z > 0, "0<=x<=y and z>0")
    lo = max(x, z)
    if lo >= y:
        return Q(0)
    return round_up(y - lo - z * logs(y / lo)[0])


class Price:
    def __init__(self, beta):
        self.beta = beta
        self.g = (C0 + beta * (C1 - C0)) / P
        self.Y, self.variation = corrections(beta)
        self.K = 2 * (self.g + NOUT * (1 - self.g)) - M1
        self.D0 = 2 * P + 2 * C1 - 1
        self.K1 = self.K - NOUT * self.D0
        self.K2 = NOUT * self.D0 - M1 * self.Y
        require(self.K1 > 0 and self.K2 > 0, "self.K1>0 and self.K2>0")
        require(
            self.D0 > 2 * self.g and self.D0 < T0 + C1 / P,
            "self.D0>2*self.g and self.D0<T0+C1/P",
        )
        self.D = beta * (1 - beta) * (C1 - C0) ** 2 / (2 * P * C0)
        require(
            self.K == M1 * self.Y + 2 * (1 - M1) * self.g,
            "self.K==M1*self.Y+2*(1-M1)*self.g",
        )
        require(2 * (C1 - C0) / P < GAP, "2*(C1-C0)/P<GAP")
        for w in [C0 / P, C1 / P]:
            cover = beta * C1 / P + (1 - beta) * w
            require(
                2 * (cover + NOUT * (1 - cover)) - M1 - (2 - M1) * w <= GAP,
                "2*(cover+NOUT*(1-cover))-M1-(2-M1)*w<=GAP",
            )

    def plane(self, x, y, close):
        """Combined upper plane, including cutoff price, in forward units."""
        """Affine bound on the nonselective part, plus D for the close class."""
        beta, g = self.beta, self.g
        d, E = 2 * g - 1, 1 - g
        y = max(x, d, min(Q(1), x / d, y))
        z = x / y
        h = (x + y) / 2
        off = max(y, g)
        require(
            P <= x <= y <= 1 and y >= d and z >= d and g <= off <= 1,
            "P<=x<=y<=1 and y>=d and z>=d and g<=off<=1",
        )
        u, v, w, v0 = [logs(t)[1] for t in (1 / z, 1 / y, min(1, h / g) / y, 1 / off)]
        ax = beta * (u / 2 + (1 - M1) * w / 2 + CUTOFF) - E
        ay = (
            beta * (M1 * ((z - d + v) / 2 - E + CUTOFF) + (1 - M1) * w / 2)
            + (1 - beta) * (1 - M0) * v0
        )
        b = g * QTAIL + beta * (M1 * (y - d) / 2 + (1 - M1) * max(0, h - g))
        b += (1 - beta) * (M0 * E + (1 - M0) * (off - g))
        if close:
            b += self.D
        return tuple(round_up(c / ELL) for c in (ax, ay, b))

    def excess(self, x, y, ratios):
        """Two switching points for the minimum of three affine ramps."""
        K, a, b = self.K, self.K1, self.K2
        v = min(Q(1), y / T0)
        r, s = ratios
        require(0 < r <= s <= 1, "0<r<=s<=1")
        z = ((1 - M1 - NOUT) * x + (1 - NOUT) * y) / a
        t = (NOUT * x - (M1 - NOUT) * y) / b
        part1 = K / 2 * integral(((1 - M1) * x + y) / K, 0, r * v)
        part2 = a / 2 * integral(z, r * v, s * v)
        part3 = Q(0)
        top = min(v, t)
        if top > s * v:
            part3 = b / 2 * round_up(t * logs(top / (s * v))[1] - top + s * v)
        part4 = AA * integral(y + (Q(1, 2) - AA) * (y - x) / AA, 0, v)
        return round_up(self.beta * (part1 + part2 + part3 + part4) / ELL)

    def bounds(self, xl, xh, yl, yh):
        """Vertex bounds on one box clipped by x<=y, no crossing of T0."""
        require(
            P <= xl <= xh <= 1 and P <= yl <= yh <= 1, "P<=xl<=xh<=1 and P<=yl<=yh<=1"
        )
        require(yh <= T0 or yl >= T0, "yh<=T0 or yl>=T0")
        if xl > yh:
            return []
        xh = min(xh, yh)
        yl = max(yl, xl)
        x0, y0 = (xl + xh) / 2, (yl + yh) / 2
        ax, ay, c = self.plane(x0, y0, yl - xh <= GAP)
        sumrate = (x0 + y0) / min(1, y0 / T0)
        r = (min(1, sumrate / self.D0), min(1, sumrate / (2 * self.g)))
        verts = {(x, y) for x in (xl, xh) for y in (yl, yh) if x <= y}
        if yl <= xh:
            verts.update({(yl, yl), (xh, xh)})
        return [(ax * x + ay * y + c + self.excess(x, y, r), x, y) for x, y in verts]


def prove(price, eta, target):
    """Adaptive bisection, stopping only when every leaf is certified."""
    fee = 2 * (1 - eta) / MESH
    require(
        eta < (1 - eta) * (3 * price.beta / 2 - 1), "eta<(1-eta)*(3*price.beta/2-1)"
    )
    small = 2 * (1 - eta) * price.beta * Z * QTAIL / (P * ELL) + fee
    additive = eta + (1 - eta) * (QTAIL / (P * ELL) + 2 * QTAIL / (P * MESH))
    require(small < target, "small-price target too tight")
    todo = [(P, Q(1), a, b, 0) for a, b in ((P, T0), (T0, Q(1)))]
    worst = (Q(0),)
    total = leaves = depth = 0
    while todo:
        xl, xh, yl, yh, level = todo.pop()
        total += 1
        vals = price.bounds(xl, xh, yl, yh)
        if not vals:
            continue
        ub = max((2 * ((1 - eta) * v + eta * x) + fee, x, y) for v, x, y in vals)
        if ub[0] < target:
            leaves += 1
            depth = max(depth, level)
            worst = max(worst, ub)
            continue
        if level >= 18:
            raise ArithmeticError("target too tight")
        xm = (xl + xh) / 2
        ym = (yl + yh) / 2
        todo.extend(
            (x0, x1, y0, y1, level + 1)
            for x0, x1 in ((xl, xm), (xm, xh))
            for y0, y1 in ((yl, ym), (ym, yh))
            if x0 <= y1
        )
    require(max(worst[0], small) < target, "max(worst[0],small)<target")
    require(additive < Q("1.147993"), "count-free additive")
    return {
        "boxes": total,
        "leaves": leaves,
        "depth": depth,
        "at": list(map(str, worst[1:])),
        "large_upper": upward(worst[0]),
        "small_upper": upward(small),
        "additive_upper": upward(additive),
        "variation_upper": upward(price.variation),
        "coefficient": str(target),
    }


def check():
    """Certify the two mode inequalities first, then the complete clipped triangle."""
    modes = [mode_checks(cfg, BETA) for cfg in MODES]
    return {"modes": modes, **prove(Price(BETA), ETA, Q("1.634395"))}
