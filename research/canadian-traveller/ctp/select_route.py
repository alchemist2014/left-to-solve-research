"""Trip snapshots and return paths in the selective returns strategy."""

from heapq import heappop, heappush
from math import inf

from .graph import Labels, shortest
from .select_frames import radius_edges, support
from .select_rules import P, Z


def shortcut(graph, y, s, known, limits, walked, cap):
    """Shortest permitted return. The distance limit applies before the step.

    Source distances use all remaining roads. A smaller distance from y never
    makes a step harder to use, so permanent labels suffice despite limits.
    """
    head = shortest(graph, s, known, cutoff=P * cap)
    queue = [(0, y)]
    dist, parent = {y: 0}, {}
    while queue:
        d, u = heappop(queue)
        if dist[u] != d:
            continue
        if u == s:
            return Labels(y, dist, parent).up(s)[::-1]
        for v, length, e in graph.adj[u]:
            if e in known or (v not in head.dist and d > limits.get(e, inf)):
                continue
            nd = d + length
            if nd < walked and nd <= Z * cap and nd < dist.get(v, inf):
                dist[v] = nd
                parent[v] = u, e
                heappush(queue, (nd, v))
    return None


class Departure:
    """Freeze all physical IDs for this trip before attempting its prefix.

    Blocks are linked in order toward t. No shortest continuation can leave
    this path of blocks. Subsequent frame edits cannot alter this snapshot.
    """

    def __init__(self, frames, selection):
        g, known = frames.g, frames.known
        root, certificate, self.head = selection
        self.start = root.gate
        self.limits = frames.thresholds()
        self.blocks = [root] + frames.attachments()
        self.links, self.inside, self.gates = {}, {}, {}
        self.ports = {block.port for block in self.blocks}
        self.tests, self.local_labels = {}, {}
        for block in self.blocks:
            if block.edge is not None:
                self.links[block.edge] = block
                self.gates[block.edge] = block.gate
            self.inside.update(dict.fromkeys(block.ids, block))
            self.local_labels[block] = shortest(g, block.port, known, allowed=block.ids)
            if known & block.ids:
                edges = radius_edges(g, block.ids, block.port, block.R, known)
                test = support(g, edges, block.port, block.R)
                self.tests[block] = test
                self.gates.update((e, test.gate(e)) for e in test.bridges)
        self.ids = frozenset(self.inside) | frozenset(self.links)
        tail = shortest(g, frames.t, known, allowed=self.ids)
        suffix = tail.up(self.start)
        self.positions = {self.start: 0}
        v = self.start
        last = None
        for i, e in enumerate(suffix):
            w = g.other(e, v)
            self.positions[w] = i + 1
            if e in self.gates:
                if self.gates[e] != w:
                    raise AssertionError("upstream step in planned suffix")
                if v in self.head.dist:
                    last = (v, i)
                if w in self.head.dist:
                    last = (w, i + 1)
            v = w
        if last is not None:
            self.join, self.index = last
            self.prefix = self.head.up(self.join)[::-1]
        else:
            self.join, self.index = self.start, 0
            _, edge, v = certificate
            self.prefix = [] if edge is None else self.head.up(v)[::-1] + [edge]
        self.suffix = suffix[self.index :]

    def backup(self, block):
        """Occurrence of the original gate, or of the later joining point."""
        i = self.positions[block.gate] - self.index
        if i <= 0:
            return self.join, len(self.prefix)
        return block.gate, len(self.prefix) + i

    def affordable(self, graph, edge):
        return any(v in self.head.dist for v in graph.edges[edge][:2])
