"""Direct walk-level simulation of the certified comb policy.

Use Python 3.11+, with assertions enabled. The solver here executes the
actual strategy on individual roads. It does not evaluate certificate
inequalities or solve a policy LP. It reads only upper.json.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
import json

from pathlib import Path
from random import Random

if not __debug__:
    raise RuntimeError('Enable assertions to run the checks.')

TABLE = json.loads(Path(__file__).with_name('upper.json').read_text())
RHO = F('3.006187')


def blend(x, x0, x1, y0, y1):
    assert x0 <= x <= x1 and x0 < x1
    return (y0*(x1-x)+y1*(x-x0))/(x1-x0)


@cache
def thresholds(r, x):
    """The four unconditional masses tau,U,C,Z at a threshold."""
    w, v = 10**6*r, 10**6*x
    a, b, grid, left, right = next(row for row in TABLE if row[0] <= w <= row[1])
    v = min(v, grid[-1])
    k = next(i for i in range(1, len(grid)) if grid[i] >= v)

    def side(policy):
        tau, rows = policy
        return [F(tau)] + [
            blend(v, grid[k-1], grid[k], F(s), F(t))
            for s, t in zip(rows[k-1], rows[k])]

    return tuple(blend(w, a, b, x, y)/10**12 for x, y in zip(side(left), side(right)))


def dist(indices, function, full):
    """Mass of every rounded virtual request on retained left arms."""
    tails = [F(0)] + [function(j) for j in indices[1:]] + [full]
    assert all(a <= b for a, b in zip(tails, tails[1:]))
    return {j: b-a for j, a, b in zip(indices, tails, tails[1:]) if b > a}


def mean(choices, cost):
    return sum(p * cost(j) for j, p in choices.items())


def uniform(x, a, b):
    assert a < b
    return min(F(1), max(F(0), (x-a)/(b-a)))


class Map:
    """Left arm numbers and left link numbers coincide. Edges use disjoint IDs."""

    def __init__(self, arms, links, r):
        self.n = n = len(arms)
        assert n == len(links)
        self.arm = [F(x) for x in arms]
        self.edge = [F(x) for x in links]
        self.price = p = [self.arm[i] + sum(self.edge[i:]) for i in range(n)]
        self.keep = k = [i for i in range(n) if all(p[i] < p[j] for j in range(i+1, n))]
        base = p[k[0]]
        self.scale = base
        self.right = b = r * base
        # Deliberately give the arms different actual exposure to a private failure.
        self.first = {'D': b/3, 'E': b*17/24}
        self.mid = {'D': b*5/12, 'E': b/24}
        self.tail = b/4
        assert all(self.first[i]+self.mid[i]+self.tail == b for i in 'DE')
        self.r = r
        if F(1, 2) <= r <= F(5, 2):
            self.tau, self.u, self.v, _ = thresholds(r, F(5))
            self.left = dist(k, lambda j: thresholds(r, p[j]/base)[1], self.u)
            self.after_y = dist(k, lambda j: thresholds(r, p[j]/base)[2], self.v)
        elif r > F(5, 2):
            self.u, self.v = F(1), F(0)
            self.left = dist(k, lambda j: (1+uniform(p[j]/base, F(1), F(5, 2)))/2, self.u)
        else:
            self.u, self.v = F(0), F(1)
            self.left = {}
            self.after_y = dist(k, lambda j: uniform(p[j]/base, F(1), F(3)), self.v)

    def route(self, i, world):
        """Walk to the target or to the first attempted blocked road."""
        if isinstance(i, int):
            cost = self.arm[i]
            for j in range(i, self.n):
                if j in world:
                    return cost, j
                cost += self.edge[j]
            return cost, None
        cost = self.first[i]
        if i in world:
            return cost, i
        cost += self.mid[i]
        if 'Y' in world:
            return cost, 'Y'
        return cost + self.tail, None

    def exact(self, world, counts):
        left = [i for i in range(self.n) if ('s', i) not in world]
        right = [i for i in 'DE' if ('s', i) not in world]
        trials = {i: self.route(i, world) for i in left + right}
        prices = [c for c, f in trials.values() if f is None]
        if not prices:
            return None
        opt = min(prices)
        if len(trials) != self.n + 2:
            counts['seen_at_start'] += 1
            best = min(trials, key=lambda i: self.price[i] if isinstance(i, int) else self.right)
            c, f = trials[best]
            return (c if f is None else 2*c+opt), opt

        def second(i):
            c, f = trials[i]
            return c if f is None else 2*c+opt

        def residual(indices, i):
            """One-closure left trial with return via its first available arm."""
            c, f = trials[i]
            if f is None:
                return c
            k = indices[0]
            assert all(j not in world for j in range(k, f))
            return c + sum(self.edge[k:f]) + self.arm[k] + opt

        def fair_right():
            return (second('D') + second('E'))/2

        def one(indices):
            if not indices:
                return fair_right()
            k = indices[0]
            a = self.price[k]
            b = self.right/a
            if b < 1:
                s = min(F(1), F(1)/(2*b))
                return (1-s)*second(k) + s*fair_right()
            if b >= 3:
                law = dist(indices, lambda j: uniform(self.price[j]/a, F(1), F(3)), F(1))
                return mean(law, lambda j: residual(indices, j))
            eta = (3-b)/(2*(1+b))
            total = eta*(second(k)+second('D'))
            if b > 1:
                law = dist(
                    indices, lambda j: (1-2*eta)*uniform(self.price[j]/a, F(1), b), 1-2*eta)
                total += mean(law, lambda j: residual(indices, j))
            return total

        def start_left(i):
            cost, f = trials[i]
            if f is None:
                return cost
            # Reverse on untried links as far as possible.
            low = self.keep[0]
            pos = f
            while pos > low and pos-1 not in world:
                pos -= 1
                if pos < i:
                    counts['untried_reverse_steps'] += 1
                cost += self.edge[pos]
            if pos > low:
                counts['reverse_blocked'] += 1
                k = next(j for j in self.keep if j >= pos)
                assert k <= i
                if k > pos:
                    counts['extra_retrace'] += 1
                cost += sum(self.edge[pos:k]) + self.arm[k]
                return cost + opt
            cost += self.arm[low]
            choices = [j for j in self.keep if j > f]
            if self.r > F(5, 2):
                return cost + one(choices)
            if not choices:
                return cost + fair_right()
            k = choices[0]
            _, U, _, Z = thresholds(self.r, self.price[k]/self.scale)
            assert U > 0
            return cost + (1-Z/U)*second(k) + (Z/U)*fair_right()

        def start_right(i):
            c, f = trials[i]
            if f is None:
                return c
            other = 'E' if i == 'D' else 'D'
            if f == 'Y':
                if other in world:
                    return 2*c + opt
                return 2*c + mean(self.after_y, lambda j: residual(self.keep, j))/self.v
            if self.r < F(1, 2):
                return 2*c + second(other)
            t = self.tau/self.v
            return 2*c + t*second(self.keep[0]) + (1-t)*second(other)

        total = mean(self.left, start_left)
        if self.v:
            total += self.v*(start_right('D')+start_right('E'))/2
        return total, opt


def run():
    counts = Counter()
    peak = F(0)
    rates = list(map(F, ['.4', '.5', '.7', '.911', '.99', '1.04', '1.08', '1.3', '1.8', '2.2', '2.5', '2.8']))
    def test(arms, edges, r):
        nonlocal peak
        m = Map(arms, edges, r)
        counts['maps'] += 1
        labels = list(range(m.n)) + list('DEY') + [('s', j) for j in list(range(m.n)) + list('DE')]
        for k in range(3):
            for world in combinations(labels, k):
                sol = m.exact(frozenset(world), counts)
                if sol is None:
                    counts['infeasible'] += 1
                    continue
                counts[f'worlds_{k}'] += 1
                online, informed = sol
                ratio = online/informed
                assert ratio <= RHO, (arms, edges, r, world, online, informed)
                peak = max(peak, ratio)

    for n in range(1, 4):
        for arms in product([1, 2, 4, 9], repeat=n):
            for edges in product([1, 4], repeat=n):
                for rate in rates:
                    test(arms, edges, rate)
    counts['exhaustive_maps'] = counts['maps']
    rng = Random(120573)
    for j in range(300):
        n = rng.randint(4, 11)
        edges = [rng.randint(1, 5) for _ in range(n)]
        arms = [100 + i*3 + rng.randint(0, 12) for i in range(n)]
        if j % 2:
            arms = [1000 + 5*i + i*i*10 for i in range(n)]
        test(arms, edges, rng.choice(rates))
    return dict(sorted(counts.items())), str(peak)


if __name__ == '__main__':
    counts, peak = run()
    print(json.dumps(dict(counts=counts, peak_ratio=peak), indent=2, sort_keys=True))

