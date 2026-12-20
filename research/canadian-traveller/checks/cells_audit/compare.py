"""Differential checks of actions, observations, total cost and bit consumption."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from ctp import cells
from ctp.graph import Graph
from ctp.sim import World, audit
from .reference import Model


MODES = ("history", "additive", "prefix")


def require(condition, *detail):
    if not condition:
        raise AssertionError(detail)


class Tape:
    def __init__(self, words):
        self.words = words
        self.index = 0

    def getrandbits(self, width):
        require(self.index < len(self.words), "unexpected draw", self.index)
        expected, value = self.words[self.index]
        require(expected == width, "draw width", self.index, expected, width)
        require(type(value) is int and 0 <= value < 2**width, "invalid word", value)
        self.index += 1
        return value


def compare(graph, source, target, blocked, mode, seed):
    """Compare both traces for a small graph with distinct terminals."""
    require(source != target, "expected different terminals")
    require(mode in MODES, "unknown mode", mode)
    closed = frozenset(blocked)
    observed = {e for e in closed if source in graph.edges[e][:2]}
    model = Model(graph, source, target, observed, mode, seed)
    finished = model.walk(closed)
    world = World(graph, source, target, closed)
    words = Tape(model.bits.tape)
    try:
        cells.navigate(
            graph,
            source,
            target,
            world.attempt,
            source_closed=observed,
            mode=mode,
            bitsource=words,
            notes=world.notes,
        )
    except ValueError as exc:
        require(not finished and "route" in str(exc), "unexpected error", str(exc))
        require(world.position == source, "gave up away from source")
    else:
        require(finished and world.position == target, "unexpected success")
        require(audit(graph, source, target, closed, world.log) == world.length, "cost")

    require(words.index == len(words.words), "unused draws")
    for label, actual, expected in (
        ("action", world.log, model.actions),
        ("note", world.notes, model.notes),
    ):
        require(
            len(actual) == len(expected), label, "length", len(actual), len(expected)
        )
        for index, (got, want) in enumerate(zip(actual, expected)):
            require(got == want, label, index, got, want)

    counts = model.stats.copy()
    counts["finished" if finished else "no_route"] += 1
    counts[mode] += 1
    counts["attempts"] += len(world.log)
    counts["draws"] += words.index
    counts["notes"] += len(world.notes)
    return counts


def _four_vertices():
    for states in product(range(3), repeat=6):
        edges = []
        closed = set()
        for i, ((u, v), state) in enumerate(zip(combinations(range(4), 2), states)):
            if state == 2:
                closed.add(len(edges))
            if state:
                edges.append((u, v, 1 + i % 2))
        yield Graph(4, edges), 0, 3, closed


def _multigraphs(rng, count):
    def length():
        return F(rng.randrange(1, 13), rng.choice([1, 1, 2, 3, 7]))

    for index in range(count):
        n = rng.randrange(3, 13)
        s, t = rng.sample(range(n), 2)
        edges = [
            (rng.randrange(n), rng.randrange(n), length())
            for _ in range(rng.randrange(3 * n))
        ]
        if index % 4:
            edges.extend((s, rng.randrange(n), length()) for _ in range(n))
        rng.shuffle(edges)
        closed = {
            i
            for i, (u, v, _) in enumerate(edges)
            if rng.randrange(10) < (2 if s in (u, v) else 7)
        }
        yield Graph(n, edges), s, t, closed


def _stars(rng, count):
    for _ in range(count):
        n = rng.randrange(10, 46)
        edges = []
        for i in range(2, n):
            edges.append((i, 1, 1))
            edges.extend(
                (0, i, rng.randrange(50, 109)) for _ in range(rng.randrange(1, 4))
            )
            if rng.randrange(3) == 0:
                edges.append((i, 1, 2))
        edges.append((0, 1, 160))
        rng.shuffle(edges)
        closed = {i for i, (u, _, _) in enumerate(edges) if u != 0}
        yield Graph(n, edges), 0, 1, closed


def run(seed=5487761, multigraphs=2600, stars=130, *, modes=MODES):
    """Replay a fixed sequence of worlds independent of the chosen modes."""
    modes = tuple(modes)
    require(modes and set(modes) <= set(MODES), "expected known modes", modes)
    require(len(set(modes)) == len(modes), "duplicate mode", modes)
    rng = Random(seed)
    stats = Counter()
    for label, cases in (
        ("four_vertices", _four_vertices()),
        ("multigraphs", _multigraphs(rng, multigraphs)),
        ("stars", _stars(rng, stars)),
    ):
        for index, (graph, s, t, closed) in enumerate(cases):
            # Preserve the original two draws per world. Prefix and additive
            # begin with the same shift and block order but distinct pilot widths.
            history_seed = rng.getrandbits(32)
            bridge_seed = rng.getrandbits(32)
            for mode in modes:
                tape_seed = history_seed if mode == "history" else bridge_seed
                try:
                    stats.update(compare(graph, s, t, closed, mode, tape_seed))
                except Exception as exc:
                    raise AssertionError(
                        (
                            label,
                            index,
                            seed,
                            mode,
                            tape_seed,
                            graph.edges,
                            s,
                            t,
                            sorted(closed),
                        )
                    ) from exc
            stats[label] += 1
    return dict(stats)
