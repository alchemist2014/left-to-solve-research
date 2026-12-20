"""The online strategy. Its sole physical input is attempt(edge_id) -> bool."""
from fractions import Fraction
from random import SystemRandom

from .graph import shortest
from .schedule import RATIO, grid, mode, precision, shift
from .tree import Tree


class _Reached(Exception):
    """Normal termination on the first visit, even in the middle of a walk."""


class Traveller:
    def __init__(self, graph, source, target, attempt, *, notes=None):
        graph.validate_vertex(source)
        graph.validate_vertex(target)
        self.graph = graph
        self.s = self.pos = source
        self.t = target
        self.attempt = attempt
        self.known = set()
        self.notes = notes

    def _note(self, *details):
        if self.notes is not None:
            self.notes.append(details)

    def _back(self, edges):
        for e in reversed(edges):
            if not self.attempt(e):
                raise ValueError("the state of a traversed edge changed")
            self.pos = self.graph.other(e, self.pos)

    def _try(self, path, stage, x):
        """On a failure record just that edge and return to this attempt's start."""
        for i, e in enumerate(path):
            if e in self.known:
                raise AssertionError("attempt on a processed failure")
            if not self.attempt(e):
                self.known.add(e)
                self._note(stage, x, e)
                self._back(path[:i])
                return False
            self.pos = self.graph.other(e, self.pos)
            if self.pos == self.t:
                raise _Reached
        return True

    def phase(self, cap, order):
        """Spend one cap in scaled units, ending at s on exhaustion or t on success."""
        if type(cap) not in (int, Fraction) or cap <= 0:
            raise ValueError("expected a positive rational cap")
        if self.pos != self.s:
            raise ValueError("a phase must begin at the source")
        if order not in ("left", "right", "exit"):
            raise ValueError("invalid phase order")
        if self.s == self.t:
            return True
        self._note("phase", cap, order)
        try:
            self._search(cap, order)
        except _Reached:
            self._note("reached", self.t)
            return True
        self._note("exhausted", self.s)
        return False

    def _search(self, cap, order):
        g, s, t, known = self.graph, self.s, self.t, self.known
        # Lengths and sums are integers. Floor each deadline independently.
        radius, local, inner, outer, limit = (cap * n // 8 for n in (1, 3, 5, 7, 8))
        tail = shortest(g, t, known, cutoff=local)
        tree = Tree(tail, radius)
        deadlines = dict.fromkeys(tree.pre, inner)
        while True:
            head = shortest(g, s, known, cutoff=limit, deadlines=deadlines, default=outer)
            candidates = {v for v in tree.pre
                          if v in head.dist and v in tail.dist
                          and head.dist[v] + tail.dist[v] <= limit}
            if not candidates:
                return
            x = tree.choose(candidates, order, known, tail.dist)
            prefix = head.up(x)
            prefix.reverse()
            self._note("entry", x, head.dist[x], tail.dist[x])
            if not self._try(prefix, "prefix", x):
                tail = shortest(g, t, known, cutoff=local)
                continue
            # Success on all local walks ends the journey inside _try.
            if self._try(tail.up(x), "direct", x):
                raise AssertionError("direct walk failed to reach the target")
            while True:
                tail = shortest(g, t, known, cutoff=local)
                roots = tree.roots(known)
                v = tree.minimum(roots[x], roots, tail.dist)
                if v not in tail.dist:
                    self._note("late", x)
                    self._back(prefix)
                    break
                path = tree.path(x, v) + tail.up(v)
                self._note("retry", x, v)
                if self._try(path, "extra", x):
                    raise AssertionError("retry failed to reach the target")


def run(graph, source, target, attempt, *, bitsource=None, notes=None):
    """Navigate from source to target without the failure set, k or OPT."""
    tr = Traveller(graph, source, target, attempt, notes=notes)
    if source == target:
        return
    if bitsource is None:
        bitsource = SystemRandom()
    bits = precision(len(graph.edges))
    first = None
    while True:
        labels = shortest(graph, target, tr.known, stop=source)
        if source not in labels.dist:
            raise ValueError("no surviving route")
        d = labels.dist[source]
        if first is None:
            first = d * shift(bitsource.getrandbits(bits), bits)
        cap = grid(first, d)
        if tr.phase(cap, mode(bitsource, bits)):
            return
        first = cap * RATIO
