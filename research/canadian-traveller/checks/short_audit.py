"""Check physical bit tapes and count the intersection of the graph families."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json
from random import Random
from checks.short import expected, _family
from ctp.graph import Graph
from ctp.short import run
from ctp.sim import World, audit


def mask_count(n, w):
    pairs = list(combinations(range(n), 2))
    m = len(pairs)
    total = feasible = 0
    for mask in range(1 << m):
        components = {i: {i} for i in range(n)}
        for i, (a, b) in enumerate(pairs):
            if mask >> i & 1:
                combined = components[a] | components[b]
                for z in combined:
                    components[z] = combined
        weight = w ** mask.bit_count() * (1 + w) ** (m - mask.bit_count())
        total += weight
        feasible += weight * sum(len(c) - 1 for c in components.values())
    return total, feasible, n * (n - 1) * total - feasible


class NeedBits(Exception):
    pass


class Tape:
    def __init__(self, bits):
        self.bits = iter(bits)
        self.offset = True

    def getrandbits(self, width):
        assert width == (1 if self.offset else 2)
        self.offset = False
        draw = next(self.bits, None)
        if draw is None:
            raise NeedBits(2**width)
        return draw


def direct(g, s, t, blocked, stats, tape=()):
    assert len(tape) <= len(blocked) + 2
    world = World(g, s, t, blocked)
    try:
        run(g, s, t, world.attempt, bitsource=Tape(tape))
    except NeedBits as request:
        (count,) = request.args
        return (
            sum(direct(g, s, t, blocked, stats, tape + (i,)) for i in range(count))
            / count
        )
    stats[len(tape) - 1] += 1
    return F(audit(g, s, t, blocked, world.log))


COUNTERS = (
    "assignments",
    "feasible_pairs",
    "unreachable_pairs",
    "phases",
    "walks",
    "with_history",
    "covered",
    "early_successes",
    "exhaustions",
)


def validate(row):
    """Check explicit family counts and the flow of physical walks between caps."""
    if not isinstance(row, dict):
        raise ValueError("invalid family record")
    for key in COUNTERS:
        if type(row.get(key)) is not int or row[key] < 0:
            raise ValueError(f"missing or invalid counter {key}")
    n, weights = row.get("n"), row.get("weights")
    if (
        type(n) is not int
        or n < 2
        or not isinstance(weights, (list, tuple))
        or not weights
    ):
        raise ValueError("invalid graph family")
    if any(type(w) is not int or w <= 0 for w in weights) or len(set(weights)) != len(
        weights
    ):
        raise ValueError("invalid weights")
    if tuple(row[k] for k in COUNTERS[:3]) != mask_count(n, len(weights)):
        raise ValueError("wrong assignment or pair counts")
    phases, covered, early = row["phases"], row["covered"], row["early_successes"]
    initial = 2 * row["feasible_pairs"]
    if (
        row["walks"] != 3 * phases
        or row["with_history"] != phases - initial
        or covered > phases
        # The last active phase for each offset includes a state at which
        # every order succeeds, even if that offset ends before coverage.
        or 3 * covered + early < 3 * initial
        or early + row["exhaustions"] != 3 * (phases - covered)
        or row["with_history"] > row["exhaustions"]
    ):
        raise ValueError("inconsistent phase totals")


def main():
    if not __debug__:
        raise RuntimeError("enable Python assertions")
    rng = Random(4581859)
    stats = Counter()
    for _ in range(160):
        n = rng.randrange(3, 9)
        edges = [
            (i, i + 1, F(rng.randrange(1, 40), rng.randrange(1, 8)))
            for i in range(n - 1)
        ]
        for _ in range(2 * n):
            a, b = rng.choices(range(n), k=2)
            edges.append((a, b, F(rng.randrange(1, 42), rng.randrange(1, 8))))
        s, t = rng.sample(range(n), 2)
        blocked = frozenset(rng.sample(range(n - 1, len(edges)), 3))
        g = Graph(n, edges)
        calculated, _ = expected(g, s, t, blocked)
        actual = direct(g, s, t, blocked, stats)
        assert calculated == actual, (g.edges, s, t, blocked, calculated, actual)
    assert stats == {1: 1032, 2: 752, 3: 960}
    families = [
        (2, [1, 2, 8]),
        (3, [1, 2, 8]),
        (4, [1, 2, 8]),
        (4, [1, 31, 32]),
        (5, [1]),
    ]
    data = json.loads((Path(__file__).parent / "results" / "short.json").read_text())
    assert [(x["n"], x["weights"]) for x in data] == families
    for x in data:
        validate(x)
    # Only absent and unit roads occur in both four-vertex families.
    overlap = _family(4, (1,), None)
    validate(overlap)
    distinct = {k: sum(row[k] for row in data) - overlap[k] for k in COUNTERS}
    report = dict(
        distinct=distinct,
        overlap={k: overlap[k] for k in COUNTERS},
        multigraphs=160,
        complete_tapes_by_phases=stats,
    )
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
