"""Two-offset strategy with a frozen tree of radius one quarter of the cap.

This deliberately simple variant has its own proof. It shares the physical
movement primitives with policy.py, but has its own entry and retry rules.
"""
from fractions import Fraction
from random import SystemRandom

from .bridge import entries
from .graph import shortest
from .policy import Traveller
from .schedule import grid
from .tree import Tree

H = Fraction(33, 32)
RATIO = H**2
ORDERS = ("left", "right", "exit", "exit")


def _select(tree, candidates, order, known, dist):
    if order == "exit":
        # The visible label consists of known failures on the frozen tree
        # path. All entries with the same label have the same component root.
        count = {tree.root: 0}
        for v in tree.pre[1:]:
            u, e = tree.parent[v]
            count[v] = count[u] + int(e in known)
        largest = max(count[x] for x in candidates)
        candidates = {x for x in candidates if count[x] == largest}
    # tree.choose breaks remaining ties between labels deterministically.
    # Within a label, the exit vertex may lack an admissible prefix.
    return tree.choose(candidates, order, known, dist)


class ShortTraveller(Traveller):
    def _search(self, cap, order):
        g, s, t, known = self.graph, self.s, self.t, self.known
        q, before, limit = cap // 4, 3 * cap // 4, cap // 1
        tail = shortest(g, t, known, cutoff=q)
        tree = Tree(tail, q)
        while True:
            head = shortest(g, s, known, cutoff=before)
            certs = entries(g, head, tail, known, limit)
            if s in tail.dist:
                certs[s] = (0, None, None)
            if not certs:
                return
            x = _select(tree, certs, order, known, tail.dist)
            length, e, u = certs[x]
            prefix = [] if e is None else head.up(u)[::-1] + [e]
            self._note("entry", x, length, tail.dist[x])
            if self._try(prefix, "prefix", x):
                if self._try(tail.up(x), "direct", x):
                    raise AssertionError("suffix missed its target")
                while True:
                    retry = shortest(g, t, known, cutoff=before, stop=x)
                    if x not in retry.dist:
                        self._note("late", x)
                        self._back(prefix)
                        break
                    self._note("retry", x)
                    if self._try(retry.up(x), "extra", x):
                        raise AssertionError("retry missed its target")
            tail = shortest(g, t, known, cutoff=q)


def run(graph, source, target, attempt, *, bitsource=None, notes=None):
    """Consume one fair offset bit and two fresh order bits per active phase."""
    tr = ShortTraveller(graph, source, target, attempt, notes=notes)
    if source == target:
        return
    rng = SystemRandom() if bitsource is None else bitsource
    first = None
    while True:
        labels = shortest(graph, target, tr.known, stop=source)
        if source not in labels.dist:
            raise ValueError("no surviving route")
        d = labels.dist[source]
        if first is None:
            first = d * H**rng.getrandbits(1)
        cap = grid(first, d, RATIO)
        if tr.phase(cap, ORDERS[rng.getrandbits(2)]):
            return
        first = cap * RATIO
