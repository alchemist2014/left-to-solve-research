"""Integer boundary checks for the map parameters, ratios and constants."""

import json
from fractions import Fraction as F
from math import isqrt


def root(x, n):
    assert x >= 0 and n > 0
    if x < 2:
        return x
    lo, hi = 0, 1 << ((x.bit_length() + n - 1) // n)
    while hi > lo + 1:
        mid = (lo + hi) // 2
        if mid**n <= x:
            lo = mid
        else:
            hi = mid
    return lo


def ceil(x):
    return -(-x.numerator // x.denominator)


def lower(K, d, s):
    assert 32768 * d**3 <= K
    u = root(K // (32768 * d**3), 5)
    h = u
    if s is not None:
        v = root(int(s // (256 * d * d)), 3)
        h = min(u, v)
    assert h > 0
    N = 4096 * d * d * h**4
    if s is not None:
        N = max(N, ceil(F(28 * d * h * h * K) / s))
    assert 4096 * d * d * h**4 <= N
    assert 8 * d * N * h <= K
    assert 256 * d * h * N >= K
    assert (32 * d * h) ** 3 <= K <= root((8 * N) ** 3, 2)
    assert (5 * K + 10 * h) <= 6 * K
    assert 6 * N <= K
    e = F(14 * h * (d * h + 1), N)
    assert e < F(1, 140)
    if s is not None:
        assert F(14 * d * h * h, N) + F(2, K**3) <= F(s, K)
    bracket = (K - 1) - 2 * d * N * h * (1 + e)
    assert bracket > F(74 * K, 100)
    assert (K - 1) * (1 - 2 * (1 + e)) > F(-102 * K, 100)
    assert 196 * K * d**3 * h**5 * 20 < K * d * h * N
    assert F(7, 8) * 14 * (F(3, 20) - F(h, N)) > F(176, 100)
    assert (1 + e) * (1 + e + F(2, K**3)) < F(102, 100)
    assert F(426 * K * d * h, 1000) - F(3, K) > F(2 * d * h, 5) * F(102 * K, 100)
    if d == 1 and s is None:
        assert ((2 * d * h * 40) // 5) ** 5 >= K
    return d * h


def check(K, a, x):
    """Compare the table with Phi via thirtieth powers. x is K times the cap."""
    assert a >= 2 and K >= 64000
    if x is None:
        phi = min(K**10, K**6 * a**12)
        d = min(int(a // 2), root(K // 32768, 3))
        assert 1 <= d and d + 1 <= a
        assert (1280 * F(2, 5) * lower(K, d, None)) ** 30 >= phi
        return phi
    x = F(x)
    assert x >= 0
    phi = min(x**30, x**15, K**10, K**6 * a**12, (x * a) ** 10)
    r3 = min(a**3, K)
    if x <= 1:
        table = x**30
    elif x**3 <= r3**2:
        table = x**15
    elif x**15 <= K**9 * r3:
        assert r3 == a**3 or x**15 == K**9 * r3
        table = (x * a) ** 10 if r3 == a**3 else K**10
    else:
        table = K**6 * r3**4
    assert table == phi
    if x == 0:
        assert 3 * K + 2 <= K * K
        return phi
    if x < 256:
        N = K // 8
        assert N >= 4096 and 8 * N <= K and (5 * K + 10) * N <= K * K
        alpha = x / 256
        assert alpha * (F(14, N) + F(2, K**3)) <= x / K
        alpha = x / 512
        lower_excess = F(2, 5) * alpha
    else:
        d = min(int(a // 2), root(K // 32768, 3), isqrt(int(x // 256)))
        assert 1 <= d and d + 1 <= a
        dh = lower(K, d, x)
        lower_excess = F(2, 5) * dh
    assert (1280 * lower_excess) ** 30 >= phi

    return phi


def constants():
    # Rational coefficients in the nested-closure estimates.
    gamma = F(1, 2**30)
    b = F(1, 2**50)
    L = 2**50
    A = 2**80
    Omega = 2**128
    risk = F(54 * (2**15 * A + 2**9 / b), Omega)
    direct = F(24 * (3 * L + 4), A)
    pilot = 66 * gamma
    omit = (8 * b + F(16, L)) * (400 + 5 / gamma)
    assert max(risk, direct) < F(1, 2**20)
    assert direct + pilot < F(1, 2**18)
    assert omit < F(1, 8)
    lag = F(1, 2**18)
    assert lag * (3 + F(1, 2**20)) / (1 - 6 * lag) < F(1, 64)
    assert F(1, 8) / (1 - 6 * lag) < F(1, 4)
    assert -F(1, 6) + F(2, 64) + F(1, 2**20) < 0

    for t in range(128, 500):
        K = 2**t
        assert K >= (13 * t) ** 11 >= (12 * (t + 1) + 1) ** 11
        assert (2 * K) ** 12 >= 2**51 * (1 + 4 * K)
    return {
        k: str(v)
        for k, v in (("risk", risk), ("direct", direct), ("pilot", pilot), ("omission", omit))
    }


def verify():
    capped = uncapped = 0
    for d in (*range(1, 12), 25, 31, 32, 33, 100, 1024):
        for h in (*range(1, 10), 13, 16, 33, 128):
            for off in (-1, 0, 1, 123456):
                K = 32768 * d**3 * h**5 + off
                if K < 32768 * d**3:
                    continue
                lower(K, d, None)
                uncapped += 1
                for v in (h, 2 * h, 3 * h):
                    for diff in (F(-1, 100), 0, F(1, 100)):
                        x = F(256 * d * d * v**3) + diff
                        if x >= 256 * d * d:
                            lower(K, d, x)
                            capped += 1

    finite = infinite = 0
    for K in (
        64000,
        64001,
        65535,
        65536,
        65537,
        2**18 - 1,
        2**18,
        2**18 + 1,
        2**32 - 1,
        2**32,
        10**18,
        2**90,
        2**128,
        2**256,
    ):
        for a in map(F, (2, F(3), F(31, 10), 4, 8, 17, 23, 40, 65, 10**22)):
            check(K, a, None)
            infinite += 1
            for x in (
                F(0),
                F(1, 10**30),
                F(1, 2),
                F(1),
                F(2),
                F(255),
                F(256),
                F(257),
                a * a - 1,
                a * a,
                a * a + 1,
                F(128) * a * a,
                F(K**2),
                F(10) ** 32,
            ):
                check(K, a, x)
                finite += 1

    return dict(
        lower_capped=capped,
        lower_uncapped=uncapped,
        uniform_capped=finite,
        uniform_uncapped=infinite,
        coefficients=constants(),
        K_powers=[128, 499],
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run size checks with assertions enabled")
    print(json.dumps(verify(), indent=2, sort_keys=True))
