"""Rational inequalities for the conditional selective-reversal bound.

Uses only the standard library. All parameter values are exact and all
numerical upper and lower checks are independent of any optimization code.
"""

from fractions import Fraction as Q
from math import ceil

N = 2**24
MESH = 2**29
P, Z, R = map(Q, (".739", ".98", ".172"))
QTAIL = 1 - P
E_SIG = Q(1, N)
SIG = Q(ceil(Q(2, 5) * N), N)
MODES = (
    (
        False,
        Q(".6538"),
        Q(".8906"),
        Q(9227637, N),
        Q(".3705"),
        Q(9009365, N),
        Q(".3552"),
    ),
    (True, Q(".6655"), Q(".87"), Q(9217168, N), Q(".39105"), Q(8740930, N), Q(".3579")),
)
_, C0, _, M0, _, _, _ = MODES[0]
_, C1, _, M1, _, J1, _ = MODES[1]
ETA, BETA = Q(1971728, N), Q(13576438, N)
X = (Z - C1) / P
NOUT = max(1 - M1, 1 - J1 + Q(1, 2**27))
AA = NOUT - M1 / 2
T0 = P + R


def require(condition, reason):
    """All proof obligations still execute under optimized Python."""
    if not condition:
        raise ArithmeticError(reason)


def upward(value):
    i = ceil(value * 10**12)
    return f"{i // 10**12}.{i % 10**12:012d}"


def downward(value):
    i = int(value * 10**12)
    return f"{i // 10**12}.{i % 10**12:012d}"


def log_bracket(t):
    require(t >= 1, "t >= 1")
    z = (t - 1) / (t + 1)
    low = sum(2 * z**k / k for k in range(1, 34, 2))
    return low, low + 2 * z**35 / (35 * (1 - z * z))


def mode_checks(mode, beta=BETA, mesh=4096):
    enabled, c, H, m, alpha, j, A = mode
    p, q = P, QTAIL
    u, T, lo = 1 - c, 2 * c - 1, 2 * c - 2 * q
    protect = Z - p if enabled else Q(0)
    retained = R if enabled else Q(0)
    ordinary = q + 1 - H
    jmin = j - Q(1, 2**27)
    require(c < p and q < T < c, "thresholds")
    require(
        2 * c - q > H and c - q - 1 + lo > 0, "local trial and funding lower bounds"
    )
    require(2 * q < lo and c - ordinary >= lo - c, "spill allowance")
    require((q * 5) / 2 < c and H - p < T, "arrival and affordable-endpoint bounds")
    require(Z - p + q < C1, "supported reverse cannot lead to validation")

    def take(W):
        return (c - retained) / (W - retained)

    MH = take(H) - E_SIG
    d = (1 - H) / (1 + MH)
    L = 2 * q - d
    g = (C0 + beta * (C1 - C0)) / p
    E = 1 - g
    require(1 + q <= g + Q(1, 2), "predecessor open alternative")
    require(
        p < lo < H < 1 and q < T and Q(1, 2) < jmin < j < m < MH < take(lo) < Q(".84"),
        'p<lo<H<1 and q<T and Q(1,2)<jmin<j<m<MH<take(lo)<Q(".84")',
    )
    require(
        j < Q(4, 7) and m < Q(2, 3) and Q(1, 2) < MH,
        "j<Q(4,7) and m<Q(2,3) and Q(1,2)<MH",
    )
    require(
        Q(1, 2**32) / (1 - take(lo)) < Q(1, 2**27), "Q(1,2**32)/(1-take(lo))<Q(1,2**27)"
    )
    require(
        A > q and alpha > q and alpha >= ordinary and protect <= q,
        "A>q and alpha>q and alpha>=ordinary and protect<=q",
    )
    require((A - q) / (1 - lo) - E_SIG > Q(1, 4), "(A-q)/(1-lo)-E_SIG>Q(1,4)")
    require(
        protect + q / 4 < A and protect + q / 2 < alpha,
        "protect+q/4<A and protect+q/2<alpha",
    )
    for D in [Q(0), q]:
        for bias, down in (
            (m, alpha + D / 2),
            (j, A + 3 * D / 4),
            (jmin, A + 3 * D / 4),
        ):
            require(
                bias * (1 - D) + (1 - bias) * (protect + D) < c,
                "bias*(1-D)+(1-bias)*(protect+D)<c",
            )
            require(
                (1 - bias) * (1 - D) + bias * down < c, "(1-bias)*(1-D)+bias*down<c"
            )
        require(
            SIG * L + (1 - SIG) * max(q, protect + D) < alpha + D / 2,
            "SIG*L+(1-SIG)*max(q,protect+D)<alpha+D/2",
        )
    require(max(q - (1 - H) / MH, T - q) >= d, "max(q-(1-H)/MH,T-q)>=d")
    require(L >= q + T / 2 and L <= T + H - p, "L>=q+T/2 and L<=T+H-p")
    require(
        c - ordinary >= 2 * q - T and ordinary + q <= c,
        "c-ordinary>=2*q-T and ordinary+q<=c",
    )
    require(L + ordinary - T < c and 2 * q < c, "L+ordinary-T<c and 2*q<c")
    require(
        c - ordinary + SIG * (c - L) >= u and c - ordinary >= (1 - SIG) * u,
        "c-ordinary+SIG*(c-L)>=u and c-ordinary>=(1-SIG)*u",
    )
    require(2 * (c - ordinary) > u, "2*(c-ordinary)>u")
    require(p + T / 2 > H and p - q > H - 2 * q, "p+T/2>H and p-q>H-2*q")
    require(
        1 + 2 * q - 2 * (H - p) < 2 * c and 2 - lo < 2 * c,
        "1+2*q-2*(H-p)<2*c and 2-lo<2*c",
    )
    require(1 + 2 * q - 3 * lo + p < 0, "1+2*q-3*lo+p<0")
    require(c - q >= u and Q(5, 2) * q < c, "c-q>=u and Q(5,2)*q<c")
    require(1 + q - c < c and H - c < q, "1+q-c<c and H-c<q")
    require(max(ordinary, L, q + 1 - lo) + q < 1, "max(ordinary,L,q+1-lo)+q<1")
    require(
        (lo - q) / 2 + Q(1, 2) - (2 * q + 1 - lo) / 2 > u,
        "(lo-q)/2+Q(1,2)-(2*q+1-lo)/2>u",
    )
    require(
        g > 3 * q and 2 * g > 1 + 2 * q and g - p > E, "g>3*q and 2*g>1+2*q and g-p>E"
    )
    if enabled:
        require(
            Z - lo <= R and R < Z - p and Z - p + q < c, "Z-lo<=R and R<Z-p and Z-p+q<c"
        )
        require(c + 1 - Z - q > u and Z - H + q < alpha, "c+1-Z-q>u and Z-H+q<alpha")
        require(c - (Z - H + q) + (c - ordinary) > u, "c-(Z-H+q)+(c-ordinary)>u")
        t = 2 * q - H + Z - T
        require(t < alpha and t + q < c and c - t > u, "t<alpha and t+q<c and c-t>u")
        require(t + q / 2 < Q(1, 2), "t+q/2<Q(1,2)")
        require(g - (Z - p + q) > 2 * E and c + E < g, "g-(Z-p+q)>2*E and c+E<g")
        require(MH * (g - 2 * q) > E + 2 * (1 - MH) * E, "MH*(g-2*q)>E+2*(1-MH)*E")
        require(MH * (g - 3 * q) > 2 * (1 - MH) * E, "MH*(g-3*q)>2*(1-MH)*E")
    else:
        require(MH * (g - 2 * q) > E, "MH*(g-2*q)>E")

    # A lower bound on each gap over every real W in [lo,H].
    def certify_cell(i):
        w = lo + (H - lo) * i / mesh
        h = lo + (H - lo) * (i + 1) / mesh
        tau = min(1, (A - q) / (1 - w)) - E_SIG
        upper = max(1 - w, u - tau * (c - q - (1 - w)))
        lower = take(h) - E_SIG
        inner = j * (1 - lower) / (1 - j)
        funded = inner * upper
        return lower * (w - 2 * q) - funded + c - h, lower * (c - 2 * q) - funded

    gaps = [min(col) for col in zip(*(certify_cell(i) for i in range(mesh)))]
    require(min(gaps) > 0, "min(gaps)>0")
    return {
        "enabled": enabled,
        "depth_upper": upward(d),
        "L_dagger_upper": upward(L),
        "induction_gaps_lower": [downward(v) for v in gaps],
        "cells": mesh,
    }


def corrections(beta):
    g = (C0 + beta * (C1 - C0)) / P
    g1 = C1 / P
    E = 1 - g
    Y = 1 - 2 * E * (1 - NOUT / M1)
    require(Q(0) < AA < NOUT < Q(1, 2) < M1, "Q(0)<AA<NOUT<Q(1,2)<M1")
    require(
        P < g < T0 < Z < 1 and T0 < Y < 1 and (1 + C0 / P) / 2 >= C1 / P,
        "P<g<T0<Z<1 and T0<Y<1 and (1+C0/P)/2>=C1/P",
    )
    require(g1 < T0, "g1<T0")
    # The first ramp is now unimodal. Its upper bound is unchanged.
    variation = (
        2 * (1 - P * g)
        + (1 + M1) * (1 - Z)
        + 2 * (C1 - C0) / P
        + M1 * (Y - T0)
        + 2 * AA * (1 - T0)
    )
    require(
        variation < 1 and 2 * beta * Z * QTAIL / P < 1,
        "variation<1 and 2*beta*Z*QTAIL/P<1",
    )
    ab = 3 * beta / 2 - 1
    require(
        0 < ab < Q(1, 2) and X < P - QTAIL and X / P < P,
        "0<ab<Q(1,2) and X<P-QTAIL and X/P<P",
    )
    require(
        Z - C1 < P - QTAIL and Z - C1 / 2 < C1 and Z - X / 2 >= max(C1, X),
        "Z-C1<P-QTAIL and Z-C1/2<C1 and Z-X/2>=max(C1,X)",
    )
    require(
        beta * Z / P >= (1 + Z) / 2 and beta * Z - ab * X > C1,
        "beta*Z/P>=(1+Z)/2 and beta*Z-ab*X>C1",
    )
    return Y, variation
