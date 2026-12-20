"""Sealed offline world, deterministic test harness and walk verification."""
from random import Random
from typing import NamedTuple

from .policy import run


class Action(NamedTuple):
    edge: int
    open: bool


def _validate(graph, e):
    graph.validate_edge(e)
    return e


class World:
    def __init__(self, graph, source, target, blocked):
        graph.validate_vertex(source)
        graph.validate_vertex(target)
        self.graph = graph
        self.position = source
        self.target = target
        self.blocked = frozenset(_validate(graph, e) for e in blocked)
        self.length = 0
        self.log = []
        self.notes = []

    def attempt(self, e):
        if self.position == self.target:
            raise ValueError("journey already complete")
        v = self.graph.other(e, self.position)
        ok = e not in self.blocked
        self.log.append(Action(e, ok))
        if ok:
            self.position = v
            self.length += self.graph.edges[e][2]
        return ok


def simulate(graph, s, t, blocked, seed, *, strategy=run, **options):
    """Only the world has the blocked set. Random(seed) is for repeatable tests."""
    world = World(graph, s, t, blocked)
    if options.get("k") is not None and options["k"] < len(world.blocked):
        raise ValueError("blockage count exceeds the advertised bound")
    strategy(graph, s, t, world.attempt, bitsource=Random(seed), notes=world.notes, **options)
    return world


def audit(graph, s, t, blocked, actions):
    """Independently validate edge incidence, real outcomes, cost and termination."""
    graph.validate_vertex(s)
    graph.validate_vertex(t)
    pos, cost = s, 0
    closed = {_validate(graph, e) for e in blocked}
    processed = set()
    for e, ok in actions:
        graph.validate_edge(e)
        u, v, length = graph.edges[e]
        if pos == t or pos not in (u, v):
            raise ValueError("discontinuous or post-arrival walk")
        if type(ok) is not bool or ok == (e in closed) or e in processed:
            raise ValueError("invalid or repeated failure")
        if ok:
            pos = v if pos == u else u
            cost += length
        else:
            processed.add(e)
    if pos != t:
        raise ValueError("incomplete journey")
    return cost


def replay(graph, s, t, actions, seed, *, strategy=run, **options):
    """Reproduce policy decisions using only the recorded endpoint outcomes."""
    tape = iter(actions)
    end = object()

    def recorded(e):
        action = next(tape, end)
        if not isinstance(action, (tuple, list)) or len(action) != 2:
            raise ValueError("invalid or exhausted tape")
        graph.validate_edge(action[0])
        if action[0] != e or type(action[1]) is not bool:
            raise ValueError("strategy diverged from tape")
        return action[1]

    strategy(graph, s, t, recorded, bitsource=Random(seed), **options)
    if next(tape, end) is not end:
        raise ValueError("unused tape")
