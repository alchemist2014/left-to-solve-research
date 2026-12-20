"""Independent transcript reconstruction for cyclic search on physical roads."""

from collections import Counter
from dataclasses import dataclass, field
from fractions import Fraction as F
from functools import cache
import json
from random import Random

if not __debug__:
    raise RuntimeError("Run this verification with assertions enabled")

from checks.apex.oracle import Tree, shapes
from checks.size.verify_cyclic_value import power, series
from ctp.graph import Graph
from ctp.sim import Action, World, audit
from ctp.cyclic import navigate


@dataclass
class Trace:
    draws: list = field(default_factory=list)
    notes: list = field(default_factory=list)
    log: list = field(default_factory=list)
    length: int = 0


def simple(m):
    roads = []
    for u in range(2, m + 2):
        roads.extend([(0, u, 1), (1, u, 1)])
    return Graph(m + 2, roads), 0, 1, set(range(1, 2 * m - 1, 2))


def _paths(g, s, t):
    """All simple paths, including parallel choices of the initial link."""
    paths = {}
    search = [(s, {s}, ())]
    while search:
        u, seen, path = search.pop()
        if u == t:
            assert path[0] not in paths
            paths[path[0]] = path
            continue
        for v, _, e in g.adj[u]:
            if v not in seen:
                search.append((v, seen | {v}, path + (e,)))
    return paths


@cache
def _shifts(U, i):
    return series(1, U), series(F(i, U), U)


def _expected(g, s, t, closed, tickets):
    trace = Trace()
    tape = iter(tickets)

    def draw(bits):
        value = next(tape, 0)
        if value == -1:
            value = 2**bits - 1
        assert 0 <= value < 2**bits
        trace.draws.append((bits, value))
        return value

    paths = _paths(g, s, t)
    costs = {x: sum(g.edges[e][2] for e in path) for x, path in paths.items()}
    minimum = {
        e: min(costs[x] for x in paths if e in paths[x]) for e in set().union(*paths.values())
    }

    # The first divergence, with (subtree minimum, edge ID) at each
    # branch, gives the complete order directly from the route strings.
    def key(x):
        return tuple((minimum[e], e) for e in paths[x][::-1])

    order = sorted(paths, key=key)
    canon = {}
    for x in order:
        for e in paths[x]:
            canon.setdefault(e, x)
    U = power(1024 * len(order) ** 2)
    shift = draw(U.bit_length() - 1)
    B, grid = _shifts(U, shift)
    high = min(costs.values()) * grid
    if shift == 0:
        high *= B
    seen = []

    def failure(leaf):
        # Earliest discovery excluding a leaf prevails, even if an outer
        # failure is discovered later in a counterexample.
        return next((e for e in seen if e in paths[leaf]), None)

    for _ in range(max(costs.values()).bit_length() + 2):
        snapshot = [x for x in order if high / B <= costs[x] < high and failure(x) is None]
        m = len(snapshot)
        A = 8 * U

        def probe(phase, index):
            row = dict(
                phase=phase,
                size=m,
                edge=None,
                failure=None,
                known=False,
                cutoff=None,
                accepted=False,
            )
            trace.notes.append(row)
            if index is None:
                return False
            leaf = row["edge"] = snapshot[index]
            f = failure(leaf)
            if f is not None:
                assert phase == "draw"
                row["known"] = True
            else:
                prefix = []
                for e in paths[leaf]:
                    trace.log.append(Action(e, e not in closed))
                    if e in closed:
                        f = e
                        seen.append(f)
                        trace.log.extend(Action(z, True) for z in prefix[::-1])
                        trace.length += 2 * sum(g.edges[z][2] for z in prefix)
                        break
                    prefix.append(e)
                if f is None:
                    trace.length += costs[leaf]
                    return True
            row["failure"] = f
            if phase == "draw" and leaf == canon[f]:
                ratio = F(costs[leaf], high)
                threshold = (ratio.numerator * A) // ratio.denominator
                row["cutoff"] = threshold
                row["accepted"] = draw(A.bit_length() - 1) < threshold
            return False

        since = 0
        while True:
            live = [i for i, x in enumerate(snapshot) if failure(x) is None]
            if not live:
                break
            if since < 10:
                index = min(live, key=lambda j: costs[snapshot[j]])
                if probe("cheap", index):
                    return trace
                since += 1
                continue
            since = 0
            D = power(m * 256)
            q = draw(D.bit_length() - 1)
            index = q % m if q // m < D // m else None
            if probe("draw", index):
                return trace
            if trace.notes[-1]["accepted"]:
                for j in list(range(index, m)) + list(range(index)):
                    if failure(snapshot[j]) is None and probe("sweep", j):
                        return trace
                assert all(failure(x) is not None for x in snapshot)
                break
        high *= B
    raise AssertionError("the tested world must have a surviving route")


def check(g, s, t, closed, tickets, *, alter=False):
    trace = _expected(g, s, t, closed, tickets)
    words = iter(trace.draws)

    class Tape:
        def getrandbits(self, width):
            bits, value = next(words, (None, None))
            assert bits == width
            return value

    if alter:
        trace.log[0] = Action(trace.log[0].edge, not trace.log[0].open)
    world = World(g, s, t, closed)
    navigate(g, s, t, world.attempt, bitsource=Tape(), notes=world.notes)
    assert next(words, None) is None
    assert trace.log == world.log
    assert trace.notes == world.notes
    assert audit(g, s, t, closed, trace.log) == trace.length == world.length
    return trace


def _families():
    for n in range(2, 6):
        for shape in shapes(n):
            tree = Tree(shape)
            for v in (
                tuple([1] * n),
                tuple(F(i + 4, 4) for i in reversed(range(n))),
                tuple((1, 5, 2, 3, 10)[i] for i in range(n)),
            ):
                g = Graph(tree.vertices, tree.roads_at(v))
                for closed in tree.worlds():
                    if all(len(closed.intersection(path)) <= 1 for path in tree.paths):
                        for i in (0, 1, -1):
                            yield "small", (g, 0, 1, closed, [i])

    # One internal closure deletes a group of three. The unblocked choice
    # can occur at any of the other positions after the tenth cheap test.
    for n in (11, 13, 23):
        tree = Tree(((),) * n + (((), (), ()),))
        values = (1,) * n + (F(5, 4), F(3, 2), 2)
        g = Graph(tree.vertices, tree.roads_at(values))
        for k in range(10, n):
            closed = (set(range(n)) - {k}) | {n}
            m = n + 3
            D = power(256 * m)
            for j in list(range(m)) + [D - 1, D - D % m - 1, D - D % m]:
                if j < D:
                    for cap in (0, -1):
                        yield "group", (g, 0, 1, closed, [0, j, cap])
    for m in (13, 23):
        U = power(1024 * m * m)
        D = power(256 * m)
        for j in range(m):
            for i in (0, 1, U // 2, U - 1):
                cap = series(F(i or U, U), U)
                cutoff = 8 * U // cap
                for roll in (cutoff - 1, cutoff):
                    yield "equal", (*simple(m), [i, j, roll, D - 1])
    rng = Random(48)
    for _ in range(2500):
        n = rng.randrange(16, 41)
        groups = []
        for i in range(n):
            groups.append(((),) * rng.randrange(2, 6) if rng.randrange(3) == 0 else ())
        tree = Tree(tuple(groups))
        outcome = rng.randrange(10, n)
        # Each group other than the winner loses on its own top edge.
        roots = list(dict.fromkeys(path[-1] for path in tree.paths))
        closed = set(roots) - {roots[outcome]}
        values = [rng.choice((1, 2, 3, 4, 9)) for _ in tree.paths]
        for i, path in enumerate(tree.paths):
            if path[-1] == roots[outcome]:
                values[i] = rng.choice((10, 12))
        g = Graph(tree.vertices, tree.roads_at(values))
        tickets = [rng.randrange(power(1024 * len(values) ** 2))]
        tickets += [rng.randrange(1024) if j % 3 else -1 for j in range(12)]
        yield "unequal", (g, 0, 1, closed, tickets)


def verify():
    counts = Counter()
    groups = Counter()
    for name, args in _families():
        trace = check(*args)
        groups[name] += 1
        counts["walks"] += 1
        counts["attempts"] += len(trace.log)
        counts["draws"] += len(trace.draws)
        counts["notes"] += len(trace.notes)
        for row in trace.notes:
            if row["phase"] != "draw":
                counts[row["phase"]] += 1
                continue
            if row["edge"] is None:
                counts["padding"] += 1
            elif row["failure"] is None:
                counts["sampled_open"] += 1
            else:
                kind = "known" if row["known"] else "new"
                if row["cutoff"] is None:
                    kind += "_other"
                else:
                    kind += "_accept" if row["accepted"] else "_reject"
                counts[kind] += 1
    for branch in (
        "cheap",
        "sweep",
        "padding",
        "sampled_open",
        "new_accept",
        "known_accept",
        "known_reject",
        "new_reject",
        "new_other",
    ):
        assert counts[branch] > 0
    return dict(groups=dict(groups), counts=dict(counts))


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2, sort_keys=True))
