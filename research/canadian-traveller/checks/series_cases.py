"""Independent recognition and endpoint-level scripted tests for the series policy."""

from itertools import combinations
from functools import cache
import json

from ctp import series
from ctp.graph import Graph
from ctp.sim import World, audit
from .series_audit import reference


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def example(spec):
    """Make equivalent data for the offline model and the online interface."""
    hidden = reference.World()
    root = reference.expression(hidden, hidden.vertex(), hidden.vertex(), spec)
    rows = []

    def append(node):
        ids = (node.edge,) if node.kind == 'E' else tuple(append(child) for child in node.children)
        rows.append((node.kind, node.s, node.t, ids))
        return len(rows) - 1

    append(root)
    # Half of the physical roads have their stored endpoints reversed.
    raw = [(v, u, w) if i % 2 else (u, v, w) for i, (u, v, w) in enumerate(hidden.road)]
    graph = Graph(hidden.next_v + 1, raw)
    return root, graph, series.validate(graph, root.s, root.t, rows)


class _Draws:
    def __init__(self, factor, marks, stops, reverse):
        self.factor, self.marks, self.stops, self.reverse = factor, marks, stops, reverse
        self.start = True
        self.ordered = self.moved = 0
        self.pending = False

    def getrandbits(self, width):
        end = 1 << width
        if width == 1:
            self.ordered += 1
            return int(self.ordered in self.reverse)
        if width == 10:
            self.moved += 1
            self.pending = True
            return int(self.moved not in self.marks)
        require(width == 46, 'unexpected random width')
        if self.pending:
            self.pending = False
            return 0 if self.moved in self.stops else end - 1
        if self.start:
            self.start = False
            require(1 <= self.factor <= end and not end % self.factor, 'bad initial factor')
            return end // self.factor - 1
        return end - 1


def exercise(spec, quota, *, n=2, factor=1, marks=(), stops=(), reverse=(), expected):
    """Deliberately small activation quotas to test rare control paths."""
    root, graph, table = example(spec)
    w = World(graph, root.s, root.t, root.w.hidden)
    cfg = series._Settings(n, quota, 208, 46, 10)
    rng = _Draws(factor, marks, stops, reverse)
    series._execute(
        graph,
        root.s,
        root.t,
        w.attempt,
        table,
        cfg,
        k=len(w.blocked),
        bitsource=rng,
        notes=w.notes,
    )
    require(not rng.pending, 'missing signal word')
    require(w.length == expected == audit(graph, root.s, root.t, w.blocked, w.log), 'wrong travel')
    return w


def recognize(maximum=5):
    """Exhaustively compare greedy reductions to all valid binary composition splits."""
    maps = positive = 0
    for n in range(2, maximum + 1):
        pairs = tuple(combinations(range(n), 2))
        vertices = [
            frozenset(x for i, uv in enumerate(pairs) if mask >> i & 1 for x in uv)
            for mask in range(1 << len(pairs))
        ]

        @cache
        def possible(mask, s, t):
            if s == t or s not in vertices[mask] or t not in vertices[mask]:
                return False
            if mask.bit_count() == 1:
                return True
            part = (mask - 1) & mask
            while part:
                right = mask ^ part
                if s in vertices[part] and t in vertices[right]:
                    common = vertices[part] & vertices[right]
                    if common == {s, t} and possible(part, s, t) and possible(right, s, t):
                        return True
                    if len(common) == 1:
                        v = next(iter(common))
                        if possible(part, s, v) and possible(right, v, t):
                            return True
                part = (part - 1) & mask
            return False

        for mask in range(1 << len(pairs)):
            edges = [(v, u, i + 1) for i, (u, v) in enumerate(pairs) if mask >> i & 1]
            try:
                series.decompose(Graph(n, edges), 0, 1)
            except ValueError:
                accept = False
            else:
                accept = True
            require(accept == possible(mask, 0, 1), ('recognition', n, mask))
            maps += 1
            positive += accept
    return dict(maps=maps, accepted=positive)


if __name__ == '__main__':
    print(json.dumps(recognize(), indent=2))
