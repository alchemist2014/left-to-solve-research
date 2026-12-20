"""Exact lower estimate for applying cyclic search outside its promise."""

from fractions import Fraction as F
import json

if not __debug__:
    raise RuntimeError("Run this verification with assertions enabled")

from checks.size.verify_cyclic import check
from checks.size.verify_cyclic_value import power, series
from ctp.graph import Graph


def shared(m, value):
    """Count tickets putting the cheapest route and value in the same bucket."""
    p = 1 - F(1, 100 * m)
    U = power(1024 * (3 * m + 1) ** 2)

    def same(i):
        # Ticket zero has lower endpoint p. For other tickets the upper
        # endpoint is p times P(i/U), excluded from the interval.
        return p * series(F(i or U, U), U) > value

    assert p <= value and same(0)
    lo, hi = 1, U
    while lo < hi:
        i = (lo + hi) // 2
        if same(i):
            hi = i
        else:
            lo = i + 1
    assert (lo == U or same(lo)) and (lo == 1 or not same(lo - 1))
    return U - lo + 1


def bound(m):
    M, K = 3 * m + 1, 2 * m + 1
    U = power(1024 * M * M)
    offset = F(1, 100 * m)
    n1, n2 = shared(m, 1), shared(m, 2)
    assert 0 < n2 <= n1 <= U
    # At most eleven groups touched per draw, even on partial rounds.
    untouched = F(m * (m - 1), 2 * (m + 3)) - F(11 * 768 * M, 255 * (m + 3))
    estimate = untouched * ((4 - 10 * offset) * n1 + 2 * n2) / U
    return U, n1, n2, untouched, estimate, K + F(380 * M, K)


def example(m):
    offset = F(1, 100 * m)
    roads = []
    closed = set()
    for j in range(m):
        v, u, x, z, y = range(5 * j + 2, 5 * j + 7)
        closed.update((8 * j, 8 * j + 2))
        roads.extend(
            [
                (1, v, offset),
                (v, u, offset),
                (u, x, offset),
                (u, z, offset),
                (v, y, offset),
                (0, x, 1 - 4 * offset),
                (0, z, 2 - 3 * offset),
                (0, y, 1 - 2 * offset),
            ]
        )
    w = 5 * m + 2
    roads.extend([(1, w, offset), (0, w, 1 - offset)])
    return Graph(w + 1, roads), closed


def verify():
    # At either side of each exact boundary, reconstruct the physical
    # walk and check that the earliest outer attempt changes as claimed.
    samples = 0
    for m in (11, 17, 29, 43):
        U, n1, n2, *_ = bound(m)
        g, closed = example(m)
        for i in (0, 1, U - n1, U - n1 + 1, U - n2, U - n2 + 1, U - 1):
            trace = check(g, 0, 1, closed, [i, 0, 0])
            if i == 0 or i > U - n1:
                both = i == 0 or i > U - n2
                assert trace.notes[10]["known"] and trace.notes[10]["accepted"]
                wanted = 6 if both else 7
                for j in range(m):
                    attempts = [n["edge"] for n in trace.notes if n["failure"] == 8 * j]
                    assert attempts == [8 * j + wanted]
                delta = F(1, 100 * m)
                assert F(trace.length, g.scale) == 1 + m * (4 - 10 * delta + 2 * both)
            samples += 1

    m = 4096
    U, n1, n2, T, cost, proposed = bound(m)
    assert cost > 8981 > 8764 > proposed
    return dict(
        groups=m,
        routes=3 * m + 1,
        closures=2 * m,
        shifts=U,
        x_w=n1,
        x_z_w=n2,
        untouched_lower=str(T),
        expected_ratio_lower=str(cost),
        false_extension=str(proposed),
        small_physical_tapes=samples,
    )


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2, sort_keys=True))
