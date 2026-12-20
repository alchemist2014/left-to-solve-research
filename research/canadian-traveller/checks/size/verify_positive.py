"""Positive-length Bayesian optima on the hidden maps, in exact units.

These values refer to the weighted distribution in size.tex. They imply
worst-instance lower bounds. They do not compute a minimax strategy.
"""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
import json

from checks.size.verify_lower import _maps, _units, case, one_level


def _check(K, scale, T, P):
    if T * (scale + 2 * K * P) > 2 * scale**2:
        raise ValueError("the bound on the tree part does not certify full probes")


def slot_cost(N, d, h, K, delta, alpha=F(1)):
    """Optimize full probes. Each failure may return on a different arm."""
    scale, step, a, tau = _units(K, delta, alpha)
    _, depth, price, cover, _, _, worlds = _maps(N, d, h, K, scale, step, a)
    _check(K, scale, max(depth.values()) * tau, max(price.values()))
    onward = {x: price[x] + depth[x] * tau for x in price}
    cheapest = {}
    for x in price:
        for f in cover[x]:
            approach = onward[x] - depth[f] * tau
            cheapest[f] = min(approach, cheapest.get(f, approach))
    informed = sum(
        mass * min(onward[x] for x in price if not cover[x] & closed)
        for closed, mass in worlds.items()
    )

    @cache
    def value(seen):
        posterior = [c for c in worlds if seen <= c]
        assert posterior
        answer = None
        for x, route in cover.items():
            if route & seen:
                continue
            success = 0
            losses = defaultdict(int)
            for closed in posterior:
                fail = route & closed
                if fail:
                    (f,) = fail
                    losses[f] += worlds[closed]
                else:
                    success += worlds[closed]
            cost = success * onward[x]
            for f, mass in losses.items():
                cost += mass * (onward[x] - depth[f] * tau + cheapest[f]) + value(seen | {f})
            answer = cost if answer is None else min(answer, cost)
        assert answer is not None
        return answer

    result = value(frozenset())
    return dict(
        N=N,
        d=d,
        h=h,
        K=K,
        delta=str(delta),
        alpha=str(alpha),
        scale=scale,
        online=result,
        informed=informed,
        states=value.cache_info().currsize,
    )


def _crossing(blocks):
    """Each block has a count, a half-return cost and a winner weight."""
    total = prefix = 0
    for count, r, mass in blocks:
        total += count * mass * (2 * prefix + (count - 1) * r)
        prefix += count * r
    return total


def _sum_poly(f, n):
    """Sum a polynomial of degree at most two over [0,n)."""
    first, second, third = f(0), f(1), f(2)
    return (
        n * first
        + (second - first) * (n * (n - 1) // 2)
        + (third - 2 * second + first) * (n * (n - 1) * (n - 2) // 6)
    )


def perfect(N, K, delta, alpha=F(1), *, replay=True):
    """One level, simple arms and a breadth-first frontier in a perfect tree.

    With replay=False the calculation takes logarithmically many arithmetic
    operations in N. Replay independently considers both branches at every rank.
    """
    if not 2 <= N <= K // 2 or K & (K - 1):
        raise ValueError("expected at least two combs and dyadic K >= 2N")
    scale, step, discount, tau = _units(K, delta, alpha)
    c, t, L = scale + step, scale + 2 * step, K - N
    w = c - discount
    height = K.bit_length()
    _check(K, scale, tau * height, t)
    side, final = c + 2 * tau, t + height * tau
    assert w * tau <= discount * c
    A = (K - 2 * N, t, t)
    B = (N, t + tau, t)
    W = (1, c, w)

    def rank(j, terminal=False):
        remaining = j * c + w + L * t
        charge = final if terminal else side
        inactive = j * (c * charge + (remaining - c) * (charge + c))
        C = (j, c + tau, c)
        active = (j * c + w) * side + L * t * final
        active += _crossing((A, B, C, W) if terminal else (W, A, B, C))
        return inactive + active

    def benefit(j):
        R = j * c + L * t
        return 2 * discount * R - 2 * w * (j + N) * tau - j * (R + w) * (final - side)

    assert benefit(0) > 0
    start, end = 0, N
    while start + 1 < end:
        mid = (start + end) // 2
        if benefit(mid) > 0:
            start = mid
        else:
            end = mid
    optimum = _sum_poly(rank, N) - _sum_poly(benefit, end)
    informed = N * ((N * c - discount) * side + L * t * final)
    if replay:
        exact = 0
        for j in range(N):
            s, v = rank(j), rank(j, True)
            assert s - v == benefit(j) and (v < s) == (j < end)
            exact += min(s, v)
        assert exact == optimum
        relaxed = one_level(N, K, delta, alpha)
        assert relaxed["informed_positive"] == informed
        assert relaxed["online"] < optimum
    return dict(
        N=N,
        K=K,
        delta=str(delta),
        alpha=str(alpha),
        scale=scale,
        first_side=end + 1 if end < N else None,
        online=optimum,
        informed=informed,
        excess=str(F(optimum, informed) - K),
    )


def verify():
    # First seven pairs also occur in the relaxed recurrence panel.
    pairs = ((2, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 6), (4, 7), (2, 8), (3, 8), (4, 8))
    examples = []
    for N, K in pairs:
        for delta, a in ((F(1, 32), F(1)), (F(1), F(1)), (F(1, 2), F(1, 2))):
            row = slot_cost(N, 1, 1, K, delta, a)
            actual = case(N, 1, 1, K, delta, a)
            assert row["online"] == actual["physical_positive"]
            assert row["informed"] == actual["informed_positive"]
            if not K & (K - 1) and K >= 2 * N:
                formula = perfect(N, K, delta, a)
                assert formula["online"] == row["online"] and formula["informed"] == row["informed"]
                row["perfect"] = True
            row["posterior_sets"] = actual["physical_states_positive"]
            examples.append(row)

    rows = [
        (1, 1, 4, 32),
        (1, 2, 6, 12),
        (1, 3, 8, 128),
        (2, 1, 6, 32),
        (2, 1, 7, 12),
        (3, 1, 8, 32),
        (2, 2, 10, 32),
    ]
    table = []
    for i, (d, h, K, den) in enumerate(rows):
        row = slot_cost(2, d, h, K, F(1, den))
        if i < 5:
            actual = case(2, d, h, K, F(1, den))
            assert row["online"] == actual["physical_positive"]
            assert row["informed"] == actual["informed_positive"]
            row["posterior_sets"] = actual["physical_states_positive"]
        table.append(row)
    large = [
        perfect(K // 8, K, 14 * a / (K // 8), a) for K, a in ((32768, F(1)), (65536, F(1, 512)))
    ]
    return dict(games=examples, table=table, examples=large)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run size checks with assertions enabled")
    print(json.dumps(verify(), indent=2, sort_keys=True))
