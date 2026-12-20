"""Exact calculations for the hidden maps in paper/size.tex.

Costs and unnormalized masses each have the common integer scale shown.
Weighted totals omit the factor common to all hidden draws. Small physical
games use a separate solver that can reverse direction at any vertex.
"""

from collections import defaultdict, deque
from fractions import Fraction as F
from functools import cache
from itertools import product
import json
from math import lcm

from checks.lower.verify_physical import solve


def _units(K, delta, alpha):
    assert 0 < alpha <= 1 and delta > 0
    tau = F(alpha, K**4)
    scale = lcm(K**4, delta.denominator, alpha.denominator, tau.denominator)
    return scale, int(scale * delta), int(scale * alpha), int(scale * tau)


def _savings(N, c, t, L, a):
    """Find the optimal terminal-first interval independently by summation."""

    # At j=m-1, the contribution is positive exactly before the cut.
    # Its constant term is positive, its leading coefficient negative.
    def benefit(j):
        R = j * c + L * t
        return 2 * a * R - j * (t - c) * (R + c - a)

    lo, hi = 0, N
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if benefit(mid) > 0:
            lo = mid
        else:
            hi = mid
    j1 = hi * (hi - 1) // 2
    j2 = hi * (hi - 1) * (2 * hi - 1) // 6
    discount = 2 * a * (c * j1 + L * t * hi)
    penalty = (t - c) * (c * j2 + (L * t + c - a) * j1)
    return hi, discount - penalty


def one_level(N, K, delta, alpha=F(1)):
    """Solve the relaxed game when every comb has exactly one side."""
    assert 2 <= N <= K - 2
    scale, step, a, tau = _units(K, delta, alpha)
    c, t, L = scale + step, scale + 2 * step, K - N
    w = c - a
    value = 0
    first = None
    for m in range(1, N + 1):
        R = (m - 1) * c + L * t
        H = R + w
        side = m * H * c + c * R + R**2
        final = m * H * t + t * (H - t) + (R - t) ** 2 + w * (c + 2 * (R - t))
        assert side - final == 2 * a * R - (m - 1) * step * H
        if side <= final:
            if first is None:
                first = m
        else:
            assert first is None
        value += (m - 1) * c * (H - c) + min(side, final)

    cut, saving = _savings(N, c, t, L, a)
    assert first == (None if cut == N else cut + 1)
    assert value == N * ((N * c + L * t) ** 2 - a * N * c) - saving
    informed = N * ((N * c - a) * c + L * t**2)
    assert value - K * informed == N * (a * L * c - N * L * step**2) - saving
    row = dict(
        N=N,
        K=K,
        delta=str(delta),
        alpha=str(alpha),
        first_side=first,
        routes=N * (K + 1),
        size=2 + N * (5 * K + 1),
        scale=scale,
        online=value,
        informed_zero=informed,
        saved=saving,
    )
    if K & (K - 1) == 0:
        actual = N * ((N * c - a) * (c + 2 * tau) + L * t * (t + K.bit_length() * tau))
        row.update(informed_positive=actual, excess=str(F(value, actual) - K))
    return row


def _maps(N, d, h, K, scale, step, discount):
    """Generate actual edges and all weighted draws on the small maps."""
    assert N >= 2 and d >= 1 and h >= 1 and K >= d * h * N + 2
    # 0 is the source, 1 is the tree root. Each other vertex names
    # its incoming tree edge. Negative IDs are source edges.
    parent = {1: None}
    depth = {1: 0}
    price, sides, spine, frontiers = {}, {}, {}, {}

    def new(p):
        node = len(parent) + 1
        parent[node] = p
        depth[node] = depth[p] + 1
        return node

    def groups(p, prefix):
        for i in range(N):
            v = p
            address = prefix + (i,)
            sides[address], spine[address] = [], []
            for r in range(1, h + 1):
                v = new(v)
                u = new(v)
                price[u] = scale + (len(prefix) * h + r) * step
                sides[address].append(u)
                spine[address].append(v)
            if len(address) < d:
                groups(v, address)
            else:
                boundary = deque((new(v), new(v)))
                while len(boundary) < K:
                    frontiers[address, len(boundary)] = tuple(boundary)
                    u = boundary.popleft()
                    boundary.extend((new(u), new(u)))
                frontiers[address, K] = tuple(boundary)
                for u in boundary:
                    price[u] = scale + (d * h + 1) * step

    groups(1, ())
    combs = sum(N**i for i in range(1, d + 1))
    assert len(parent) == 1 + 2 * h * combs + (2 * K - 2) * N**d
    assert len(price) == h * combs + K * N**d
    cover = {}
    minimum = {}
    for x, cost in price.items():
        path = set()
        v = x
        while v != 1:
            path.add(v)
            minimum[v] = min(cost, minimum.get(v, cost))
            v = parent[v]
        cover[x] = frozenset(path)
    assert len(minimum) == len(parent) - 1
    for address, chain in spine.items():
        assert all(minimum[v] == price[u] for v, u in zip(chain, sides[address]))

    patterns = []
    worlds = defaultdict(int)
    rows = [r for r in product(range(h + 1), repeat=N) if r.count(0) == 1]
    assert len(rows) == N * h ** (N - 1)
    for draw in product(rows, repeat=d):
        prefix = ()
        active = set()
        slots = set()
        for row in draw:
            for i, j in enumerate(row):
                here = prefix + (i,)
                if j:
                    slots.update(sides[here][: j - 1])
                    slots.add(spine[here][j - 1])
                else:
                    slots.update(sides[here])
                    active.update(sides[here])
            prefix += (row.index(0),)
        slots.update(frontiers[prefix, K - len(slots)])
        assert len(slots) == K and len(active) == d * h
        assert all(len(path & slots) == 1 for path in cover.values())
        weights = {f: minimum[f] - (discount if f in active else 0) for f in slots}
        patterns.append(weights)
        for win, w in weights.items():
            assert w > 0
            worlds[frozenset(slots - {win})] += w
    return parent, depth, price, cover, minimum, patterns, worlds


def _game(price, cover, minimum, patterns, worlds, K):
    """Minimize over fresh arms, then reprice the optimum by winner."""
    best_arm = {}

    @cache
    def test(seen):
        possible = [closed for closed in worlds if seen <= closed]
        assert possible
        total = sum(worlds[closed] for closed in possible)
        best = None
        for x, path in cover.items():
            if path & seen:
                continue
            branches = defaultdict(int)
            for closed in possible:
                for f in path & closed:
                    branches[f] += worlds[closed]
            value = price[x] * total
            value += sum(mass * minimum[f] + test(seen | {f}) for f, mass in branches.items())
            if best is None or value < best:
                best, best_arm[seen] = value, x
        assert best is not None
        return best

    optimum = test(frozenset())
    replay = informed = 0
    for weights in patterns:
        seen = frozenset()
        remaining = sum(weights.values())
        prev = debit = premium = loss = 0
        exact = direct = 0
        for _ in range(K):
            x = best_arm[seen]
            (f,) = cover[x].intersection(weights)
            assert f not in seen
            c, w = minimum[f], weights[f]
            exact += remaining * price[x] + (remaining - w) * c
            direct += w * c
            loss += sum((c - minimum[g]) ** 2 for g in seen)
            debit += (c - w) * ((K - 1) * c - 2 * prev)
            premium += remaining * (price[x] - c)
            remaining -= w
            prev += c
            seen = seen | {f}
        assert remaining == 0 and seen == weights.keys()
        assert exact - K * direct == debit + premium - loss
        informed += direct
        replay += exact
    assert replay == optimum
    return optimum, informed, len(best_arm)


def case(N, d, h, K, delta, alpha=F(1), *, physical=True):
    scale, step, discount, tau = _units(K, delta, alpha)
    parent, depth, price, cover, minimum, patterns, worlds = _maps(
        N, d, h, K, scale, step, discount
    )
    online, informed, states = _game(price, cover, minimum, patterns, worlds, K)
    row = dict(
        N=N,
        d=d,
        h=h,
        K=K,
        delta=str(delta),
        alpha=str(alpha),
        routes=len(price),
        worlds=len(worlds),
        draws=len(patterns),
        states=states,
        scale=scale,
        online=online,
        informed_zero=informed,
    )
    if physical:
        edges = {-x: (0, x, cost) for x, cost in price.items()}
        for length, suffix in ((0, "zero"), (tau, "positive")):
            edges.update({v: (v, p, length) for v, p in parent.items() if v != 1})
            actual, direct, count = solve(0, 1, edges, worlds, failures=K - 1)
            assert direct == sum(
                mass
                * min(
                    price[x] + length * depth[x] for x, path in cover.items() if not path & closed
                )
                for closed, mass in worlds.items()
            )
            if length == 0:
                assert actual == online and direct == informed
            else:
                assert actual >= online and direct > informed
            row["physical_" + suffix] = actual
            row["physical_states_" + suffix] = count
            row["informed_" + suffix] = direct
    return row


def uniform():
    """Constants for the single-level lower bound with scaled discount."""
    C = 1 + F(14, 4096)
    T = 1 + F(28, 4096)
    B = 32768
    informed = C**2 / 7 + T**2 + F(3, B**3)
    extra = 1 - F(182, 4096) - T * (F(1, 7) + F(3, 8192)) - C / 1029 - F(3, B**2)
    assert extra > F(7, 10) * informed
    return dict(uniform=str(extra / informed), margin=str(extra - F(7, 10) * informed))


def main():
    examples = [
        one_level(K // 8, K, 14 * a / (K // 8), a) for K, a in ((32768, F(1)), (65536, F(1, 512)))
    ]
    games = []
    for N, K in ((2, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 6), (4, 7)):
        for delta, alpha in ((F(1, 32), F(1)), (F(1), F(1)), (F(1, 2), F(1, 2))):
            answer = one_level(N, K, delta, alpha)
            game = case(N, 1, 1, K, delta, alpha)
            for field in ("online", "informed_zero", "informed_positive", "routes", "scale"):
                if field in answer:
                    assert answer[field] == game[field]
            games.append(dict(game, first_side=answer["first_side"]))
    rows = [
        (1, 1, 4, 32),
        (1, 2, 6, 12),
        (1, 3, 8, 128),
        (2, 1, 6, 32),
        (2, 1, 7, 12),
        (3, 1, 8, 32),
        (2, 2, 10, 32),
    ]
    deeper = [case(2, d, h, K, F(1, j), physical=i < 5) for i, (d, h, K, j) in enumerate(rows)]
    print(
        json.dumps(
            dict(examples=examples, one_level=games, table=deeper, **uniform()),
            indent=2,
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run size checks with assertions enabled")
    main()
