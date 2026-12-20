"""Finite arithmetic and exact conditional expectations for the cyclic rule.

This checker is independent of the program's graph routines and policy.
Conditional costs use full route prices twice for a failed round trip.
"""

from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
import json
from math import factorial

if not __debug__:
    raise RuntimeError("Run this verification with assertions enabled")


def power(n):
    return 1 << (n - 1).bit_length()


def series(x, U):
    return sum(F(x) ** i / factorial(i) for i in range(U.bit_length() + 3))


def constants():
    # A lower and upper bound for e by its positive series.
    lo = sum(F(1, factorial(i)) for i in range(6))
    hi = lo + F(2, factorial(6))
    assert F(8, 3) < lo < hi < F(68, 25) < F(11, 4)
    assert F(1, 3 * hi) > F(1, 10)
    saving = F(3, 22)
    assert F(4, 5) - 9 / (5 * lo) > saving
    assert F(255, 256) * (F(25, 68) - F(1, 512)) > F(4, 11)
    waiting = 2 * (10 + F(11, 4)) * F(11, 4)
    count = F(51, 22)
    pay = waiting * (1 + count / (4 * saving))
    assert 6 + 3 + 2 * count < 14
    total = pay + 6 * (F(7, 4) + F(14 * 6, 1024))
    assert total < 380
    return dict(
        waiting=str(waiting), count=str(count), saving=str(saving), pay=str(pay), total=str(total)
    )


def _bounds(v):
    if v < F(1, 3) or v > 3:
        return F(1), F(1)
    t = abs((v - 1) / (v + 1))
    assert t <= F(1, 2)
    # Odd-power series for |log v|. Bound the tail by a geometric sum.
    lo = sum(2 * t**j / j for j in range(1, 61, 2))
    return min(lo, 1), min(1, lo + 2 * t**61 / (61 * (1 - t * t)))


def separation():
    total = equality = 0
    for M in (1, 2, 3, 4, 6, 13, 31):
        U = power(1024 * M**2)
        B = series(1, U)
        assert F(2, factorial(U.bit_length() + 3)) < F(1, 4 * U)
        assert F(8, 3) < B < F(68, 25)

        @cache
        def anchor(i):
            return series(F(i, U), U)

        def rank(x):
            shift = 0
            while x >= B:
                x /= B
                shift += U
            while x < 1:
                x *= B
                shift -= U
            return bisect_right(range(U), x, key=anchor) + shift

        ratios = (
            1 / B,
            F(1, 3),
            F(3, 8),
            F(9, 10),
            1 - F(1, 2**30),
            F(1),
            1 + F(1, 2**30),
            F(6, 5),
            F(5, 2),
            B,
            F(3),
            F(1000),
            F(1, 9),
        )
        for v in ratios:
            lo, hi = _bounds(v)
            for i, mult, z in product(
                (0, 1, U // 2, U - 1), (B**-6, F(1), B**9, 100003), (-1, 0, 1)
            ):
                p = anchor(i) * mult * (1 + F(z, 2**90))
                diff = min(1, F(abs(rank(p) - rank(p * v)), U))
                assert max(abs(diff - lo), abs(diff - hi)) <= F(2, U)
                price = v * (1 - diff) if v >= 1 else v * (1 + diff) + diff * (1 - v) / 5
                assert 1 + F(6, U) - price >= 3 * hi**2 / 22
                total += 1
                equality += int(z == 0 and mult != 100003)
    return dict(cases=total, equality=equality)


def circle(prices):
    n = len(prices)
    out = [F(0)] * n
    L = sum(prices)
    for i, price in enumerate(prices):
        for side in (0, 1):
            cost = 0
            for j in range(n):
                x = (i + j + side) % n
                out[x] += F(price, 2 * L) * (cost + prices[x])
                cost += 2 * prices[x]
    assert out == [L] * n
    return tuple(out)


def bucket(intervals, b):
    """A list of failed intervals and open singletons, in cyclic order."""
    assert b >= 1
    m = sum(len(xs) for _, xs in intervals)
    # An earlier bucket needs a separate surviving route in a later bucket.
    M = m + int(all(failed for failed, _ in intervals))
    U = power(1024 * M * M)
    B = series(1, U)
    size = power(256 * m)
    wt = F(size // m, size)
    assert m * wt >= F(255, 256)
    opens = set()
    prices = []
    tickets = []
    count = Counter()

    for i, (failed, xs) in enumerate(intervals):
        assert min(xs) == xs[0] and 1 <= min(xs) <= max(xs) < B
        if not failed:
            assert len(xs) == 1
            opens.add(i)
        prices.append(F(xs[0]))
        tickets.extend((i, j, F(x)) for j, x in enumerate(xs))
    ids = frozenset(range(len(prices)))
    failures = ids - opens
    p = min((prices[i] for i in opens), default=F(3))
    approval = [F((8 * U * value) // B, 8 * U) for value in prices]
    assert min(approval) > F(1, 3)
    prefix = {}
    if opens:
        w = min(opens, key=lambda i: (prices[i], i))
        slots = sorted(failures | {w})
        n = len(slots)
        L = sum(prices[i] for i in slots)
        circle([prices[i] for i in slots])
        mass = sum(approval[i] for i in slots)
        assert mass * wt >= F(4 * n, 11 * m)
        rounded = F(0)
        for j, slot in enumerate(slots):
            for side in (0, 1):
                sweep = slots[j + side :] + slots[: j + side]
                before = prefix[slot, side] = set(sweep[: sweep.index(w)])
                rounded += sum(prices[i] for i in before) * approval[slot] / mass
        assert abs(rounded - (L - p)) <= F(3 * len(failures), U) * p

    def sweep(index, live):
        amount = F(0)
        for k in range(1, len(prices)):
            j = (index + k) % len(prices)
            if j not in live:
                continue
            if j in opens:
                return amount, prices[j]
            if opens:
                assert j in prefix[index, 0] and j in prefix[index, 1]
            amount += 2 * prices[j]
        assert not opens
        return amount, F(0)

    @cache
    def values(start):
        count["states"] += 1
        live = set(start)
        spend = F(0)
        for _ in range(b):
            if not live:
                return spend, F(0), F(0), F(0)
            i = min(live, key=lambda j: (prices[j], j))
            if i in opens:
                return spend, F(0), prices[i], F(0)
            spend += 2 * prices[i]
            live.remove(i)
        if not live:
            return spend, F(0), F(0), F(0)
        sums = [spend, F(0), F(0), F(1)]
        total = F(0)
        # Aggregate all equiprobable tickets for each snapshot leaf.
        for ticket in range(m + 1):
            chance = wt if ticket < m else 1 - m * wt
            if not chance:
                continue
            remaining = frozenset(live)
            accept = F(0)
            total += chance
            if ticket == m:
                count["padding"] += 1
            else:
                i, j, x = tickets[ticket]
                if i in opens:
                    count["sampled_open"] += 1
                    sums[2] += chance * x
                    continue
                known = i not in live
                count[("old" if known else "new") + ("_canonical" if j == 0 else "_other")] += 1
                if not known:
                    remaining = remaining - {i}
                    sums[0] += 2 * x * chance
                    if not opens:
                        assert 2 * (x - prices[i]) <= 2 * p - spend / b
                if j == 0:
                    accept = approval[i]
                    tail, win = sweep(i, remaining)
                    sums[1] += chance * accept * tail
                    sums[2] += chance * accept * win
            for k, val in enumerate(values(remaining)):
                sums[k] += chance * (1 - accept) * val
        assert total == 1
        return tuple(sums)

    pre, swept, success, draws = values(ids)
    assert draws <= len(failures) // b
    if opens:
        assert p <= success < B * p and swept <= rounded
        assert draws <= 1 / (wt * mass)
        assert pre / p <= min(2 * B * (n - 1), 2 * (b + B) / (wt * mass))
        if b == 10:
            assert pre / p <= min(F(51 * (n - 1), 22), F(561 * m, 8 * n))
    else:
        base = 2 * sum(prices)
        assert success == 0 and base <= pre + swept <= base + (2 * p * len(prices) - base) / b
    return dict(pre=pre, sweep=swept, success=success, draws=draws, counts=count)


def equal_walk():
    # Thirteen two-link routes of length two, all last edges but the
    # last route's closed. One draw, possibly followed by an acceptance.
    # P(0) belongs to the lower boundary. The other first grid points
    # are strict upper boundaries for the bucket containing price one.
    m = 13
    U = power(1024 * m * m)
    D = power(256 * m)
    select = F(D // m, D)
    deg = U.bit_length() + 2
    den = factorial(deg) * U**deg
    coeff = [den // (factorial(i) * U**i) for i in range(deg + 1)][::-1]
    approvals = 0
    for j in range(1, U + 1):
        numerator = 0
        for c in coeff:
            numerator = numerator * j + c
        assert den < numerator < 3 * den
        approvals += (8 * U * den) // numerator
        if j in (1, U // 2, U - 1, U):
            assert F(numerator, den) == series(F(j, U), U)
    acceptance = F(approvals, 8 * U * U)
    mean = 13 - 2 * select - select * acceptance
    assert 12 < mean < 13
    return dict(shifts=U, index_draw_mass=str(select), approval_sum=approvals, mean_ratio=str(mean))


def verify():
    totals = Counter()
    prices = (F(1), F(3, 2), F(2), F(5, 2))
    for n in range(1, 6):
        for z, vec in enumerate(product(prices, repeat=n)):
            for opens in ((), (z % n,), (z % n, (z + 2) % n)):
                groups = []
                for i, v in enumerate(vec):
                    extra = (F(21, 8), v) if i not in opens and (i + z) % 3 == 0 else ()
                    groups.append((i not in opens, (v,) + extra))
                totals["small_target" if opens else "small_earlier"] += 1
                totals.update(bucket(groups, 1 + z % 2)["counts"])
    for n in (13, 23):
        for w, z in product((None, 0, n // 2, n - 1), range(3)):
            groups = []
            for i in range(n):
                v = F(21, 8) if i == w else prices[(3 * i + z) % 4]
                extra = (F(21, 8), v) if i != w and (i + z) % 2 else ()
                groups.append((i != w, (v,) + extra))
            totals["real_target" if w is not None else "real_earlier"] += 1
            totals.update(bucket(groups, 10)["counts"])
    assert all(totals[x] for x in ("old_canonical", "new_other", "padding", "sampled_open"))
    return dict(
        constants=constants(), separation=separation(), law=equal_walk(), buckets=dict(totals)
    )


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2, sort_keys=True))
