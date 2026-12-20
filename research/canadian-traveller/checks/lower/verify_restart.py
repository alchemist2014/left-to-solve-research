"""Check the eight-world monotone-restart prior and direct series products.

No external dependencies. The dynamic program allows arbitrary history
dependence. It chooses a new complete directed route after any failure and
observes the full open prefix and first closed link. Each failed trial costs
one in this check. The geometric lower bound in the note then follows by the
common prefix and the mandatory return.
"""
from fractions import Fraction
from functools import cache
from itertools import product


def square(g):
    choices = list(product(range(2), repeat=2))
    routes = [((g, "a", i), (g, "b", i, j), (g, "c", j)) for i, j in choices]
    states = [frozenset([(g, "b", i, j), other]) for i, j in choices
              for other in [(g, "a", 1-i), (g, "c", 1-j)]]
    return routes, states


def one(g):
    routes = [((g, "single", i),) for i in range(2)]
    return routes, [frozenset(p) for p in routes]


def verify(k):
    gadgets = [square(j) for j in range(k // 2)]
    if k % 2:
        gadgets.append(one(k // 2))
    routes = [sum(items, ()) for items in product(*(g[0] for g in gadgets))]
    states = [frozenset.union(*items) for items in product(*(g[1] for g in gadgets))]
    assert all(any(w.isdisjoint(p) for p in routes) for w in states)
    answers = [[next((e for e in p if e in w), None) for w in states]
               for p in routes]

    @cache
    def total(live):
        optimum = len(live) * (k + 1)
        for reply in answers:
            groups = {}
            for j in live:
                e = reply[j]
                if e is not None:
                    groups.setdefault(e, []).append(j)
            if not groups:
                return 0
            if max(map(len, groups.values())) == len(live):
                continue
            score = sum(len(parts) + total(tuple(parts)) for parts in groups.values())
            optimum = min(optimum, score)
        assert optimum <= len(live) * k
        return optimum

    mean = Fraction(total(tuple(range(len(states)))), len(states))
    target = Fraction(9, 8) * (k // 2) + Fraction(1, 2) * (k % 2)
    assert mean == target
    print(k, len(routes), len(states), mean, 1+2*mean, total.cache_info().currsize)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print("k routes worlds failures limit posterior-count")
    for k in range(1, 7):
        verify(k)

