"""Couple actual TTSP travel to a separate solver with proof checks enabled.

For each hidden world compare the entire tape of endpoint outcomes and private
draws. Only the independent reference sees the hidden set before testing.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
import json
from math import inf
from random import Random

from ctp import series
from ctp.sim import audit, World
from .series_cases import example, require, recognize
from .series_audit import reference as ref


class Draws:
    coupled = True

    def __init__(self, seed):
        self.rng = Random(seed)
        self.draws = []

    def getrandbits(self, width):
        word = self.rng.getrandbits(width)
        self.draws.append((width, word))
        return word

    def randrange(self, n):
        require(n == 2, 'nonbinary reversal')
        return self.getrandbits(1)


def replay_one(spec, seed, *, settings=None, bound=None):
    model, graph, table = example(spec)
    hidden = model.w
    s, t = model.s, model.t
    if model.shortest(hidden.hidden)[0] == inf:
        return None
    k = len(graph.edges) if bound is None else bound
    cfg = settings or series.parameters(k)
    require(cfg is not None, 'coupling needs active parameters')
    travel = World(graph, s, t, hidden.hidden)
    production = Draws(seed)
    if settings is None:
        series.navigate(graph, s, t, travel.attempt, expression=table, k=k, bitsource=production)
    else:
        series._execute(graph, s, t, travel.attempt, table, cfg, k=k, bitsource=production)
    require(audit(graph, s, t, hidden.hidden, travel.log) == travel.length, 'endpoint audit')

    independent = Draws(seed)
    distance = 0
    for num in range(1, len(hidden.hidden) + 2):
        m = model.checked(hidden.known)[0]
        budget = Fraction(m << cfg.bits, independent.getrandbits(cfg.bits) + 1)
        check = ref.Audit(
            model,
            independent,
            cfg.quota,
            cfg.n,
            cfg.n,
            Fraction(1, 1 << cfg.mark),
            0,
            budget,
            k=k,
            alpha=cfg.rate,
            bits=cfg.bits,
        )
        done = check.finish()
        distance += check.total
        if done:
            break
        require(model.checked(hidden.known)[0] > budget, 'insufficient price increase')
    else:
        raise AssertionError(('failed to finish', seed))
    require(hidden.log == travel.log and distance == travel.length, ('movements', seed, spec, cfg))
    require(independent.draws == production.draws, ('random tape', seed, spec, cfg))
    return dict(
        worlds=1,
        cost=distance,
        attempts=len(hidden.log),
        rounds=num,
        draws=len(production.draws),
        failures=len(hidden.known),
    )


@cache
def forms(n):
    """All ordered binary expressions, with each edge open or closed and costing 1 or 2."""
    if n == 1:
        return (1, 2, -1, -2)
    return tuple(
        (op, a, b) for j in range(1, n) for op, a, b in product(('S', 'P'), forms(j), forms(n - j))
    )


def varied(rng, edges):
    n = rng.choice([2, 3, 4, 8])
    return series._Settings(
        n,
        rng.choice([1, 1, 2, 3]),
        rng.choice([2, 8, 8 * n]),
        ((edges + 1) ** 4 - 1).bit_length(),
        rng.randint(1, 4),
    )


def suite():
    small = Counter()
    generated = Counter()
    real = Counter()
    ref.TOTAL.clear()
    rng = Random(4750131)
    for n in range(1, 5):
        for spec in forms(n):
            small['assignments'] += 1
            small.update(replay_one(spec, rng.getrandbits(32), settings=varied(rng, n)) or {})
    for seed in range(10000):
        rng = Random(7120811 + seed)
        spec = ref.sample(rng, rng.randint(2, 6))
        root, _, _ = example(spec)
        if root.shortest(root.w.hidden)[0] == inf:
            spec = ('P', spec, rng.randint(1, 150))
        if type(spec) is int:
            spec = ('P', spec, rng.randint(2, 70))
        generated.update(replay_one(spec, seed, settings=varied(rng, len(root.w.road) + 1)))
    # Exactly prescribed parameters, including the probability grid and quota.
    bundle = ('P', *(('S', 1, -1) for _ in range(1352)), 2)
    other = ('P', -3, 3)
    for j, parts in enumerate(((bundle, other), (other, bundle))):
        real.update(replay_one(('S', *parts), 52931 + j, bound=2703))
    return dict(
        recognition=recognize(),
        small_controls=small,
        random_controls=generated,
        production=real,
        combined_invariants=ref.TOTAL,
    )


if __name__ == '__main__':
    print(json.dumps(suite(), sort_keys=True, indent=2))
