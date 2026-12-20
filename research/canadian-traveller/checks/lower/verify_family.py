"""Exact small posterior search and rational checks of the k-group bound."""
from fractions import Fraction as Q
from functools import cache
from itertools import permutations
import json


def parameters(k):
    if k == 3:
        return Q(1, 30), Q(5, 59)
    return Q(1, 8*k if k <= 5 else 4*k), Q(k, 50)


def prior(k, y):
    """Status symbols for trunk dead, costly winner, cheap winner, dead, free."""
    output = {}
    for i in range(k):
        for letter, w in [("X", 1+y), ("Y", 1)]:
            row = ["T"] * k
            row[i] = letter
            output["".join(row)] = w
    for i, j in permutations(range(k), 2):
        row = ["T"] * k
        row[i], row[j] = "B", "O"
        output["".join(row)] = 1
    return output


def enumerate_game(k, x, y):
    """Bayes solver directly minimizes every test at every posterior."""
    worlds = prior(k, y)
    @cache
    def visit(live):
        optimum = None
        for i in range(k):
            for winning, price in [("Y", Q(1)), ("X", 1+x)]:
                trunk, leaf = [], []
                cost = 0
                for world in live:
                    w = worlds[world]
                    cost += price * w
                    if world[i] == "T":
                        trunk.append(world)
                        cost += w
                    elif world[i] not in (winning, "O"):
                        leaf.append(world)
                        cost += price * w
                if max(len(trunk), len(leaf)) == len(live):
                    continue
                if trunk:
                    cost += visit(tuple(trunk))
                if leaf:
                    cost += visit(tuple(leaf))
                optimum = cost if optimum is None else min(optimum, cost)
        assert optimum is not None
        return optimum
    informed = sum((1+x if "X" in w else 1)*p for w, p in worlds.items())
    bayes = visit(tuple(worlds))
    return informed, bayes, visit.cache_info().currsize


def formula(k, x, y):
    assert y >= x > 0
    d = k*((1+y)*(1+x)+k)
    g = k*(y-x-k*x*y) + sum(min(0, (n*n+1+(n-1)*y)*x-2*y)
                             for n in range(1, k+1))
    return d, g


def main():
    result = {}
    for k in list(range(3, 31))+[50, 100, 1000]:
        x, y = parameters(k)
        d, g = formula(k, x, y)
        eps = (g-d/500)/(4*(k+1+Q(1, 500))*k*(1+y+k))
        assert eps > 0
        value = (g+(k+1)*d)/(d+2*eps*k*(1+y+k))
        assert value > k+1+Q(1,500)
        item = {"arm_gap":str(g/d), "epsilon":str(eps),
                "finite_gap":str(value-(k+1))}
        if k <= 6:
            informed, bayes, count = enumerate_game(k, x, y)
            assert informed == d
            assert bayes == g+(k+1)*d
            item["posteriors"] = count
        if k >= 11:
            assert g >= Q(13, 3000)*k*k-Q(1,4)
            assert d == Q(51,50)*k*k+Q(201,200)*k+Q(1,4)
        result[k] = item
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    main()

