"""Cyclic search on a tree of routes (paper/cyclic.tex).

The bound assumes at most one closed link on each simple s,t route.
Only the map and responses to attempted movements are visible to the rule.
"""

from fractions import Fraction
from random import SystemRandom

from .apex import _Routes, _bits, _buckets, _exp


def _layout(routes):
    """Sort children once. Every pruned subtree then starts with a cheapest leaf."""
    nodes = [None]
    for parent in nodes:
        nodes.extend(routes.children.get(parent, ()))
    first = {}
    order = {}
    for e in reversed(nodes):
        if e in routes.price:
            first[e] = e
        else:
            children = routes.children[e]
            order[e] = sorted(children, key=lambda j: (routes.price[first[j]], j))
            first[e] = first[order[e][0]]

    rank = {}
    stack = [None]
    while stack:
        e = stack.pop()
        if e in routes.price:
            rank[e] = len(rank)
        else:
            stack.extend(reversed(order[e]))
    return first, rank


class _Bucket:
    def __init__(self, routes, layout, bucket, high, rng, bits, notes):
        self.routes = routes
        self.first, rank = layout
        self.snapshot = tuple(sorted(bucket, key=rank.__getitem__))
        self.live = set(self.snapshot)
        self.size = len(self.snapshot)
        self.blocker = {}
        self.high = high
        self.rng = rng
        self.accept_bits = bits + 3
        self.notes = notes

    def _probe(self, leaf):
        loss = self.routes.probe(leaf)
        if loss is None:
            return None
        failed, lost_leaves = loss
        for x in lost_leaves:
            if x in self.live:
                self.live.remove(x)
                self.blocker[x] = failed
        return failed

    def _note(self, phase, leaf, failed, *, known=False, accepted=False, cutoff=None):
        if self.notes is not None:
            self.notes.append(
                dict(
                    phase=phase,
                    edge=leaf,
                    failure=failed,
                    size=self.size,
                    known=known,
                    accepted=accepted,
                    cutoff=cutoff,
                )
            )

    def _sweep(self, index):
        # The pivot interval is already gone. Starting at the pivot or just
        # after its interval yields identical physical choices.
        for i in range(1, self.size):
            leaf = self.snapshot[(index + i) % self.size]
            if leaf in self.live:
                failed = self._probe(leaf)
                self._note("sweep", leaf, failed)
                if failed is None:
                    return True
        return False

    def search(self):
        cheapest = iter(sorted(self.snapshot, key=self.routes.price.__getitem__))
        width = _bits(256 * self.size)
        tickets = 1 << width
        while self.live:
            for _ in range(10):
                if not self.live:
                    return False
                leaf = next(x for x in cheapest if x in self.live)
                failed = self._probe(leaf)
                self._note("cheap", leaf, failed)
                if failed is None:
                    return True
            if not self.live:
                return False

            # Draw from the original snapshot even after exclusions. Reject
            # leftover tickets without another draw until the next round.
            ticket = self.rng.getrandbits(width)
            if ticket >= tickets - tickets % self.size:
                self._note("draw", None, None)
                continue
            index = ticket % self.size
            leaf = self.snapshot[index]
            known = leaf in self.blocker
            failed = self.blocker[leaf] if known else self._probe(leaf)
            accepted, cutoff = False, None
            if failed is not None and self.first[failed] == leaf:
                cutoff = ((1 << self.accept_bits) * self.routes.price[leaf]) // self.high
                accepted = self.rng.getrandbits(self.accept_bits) < cutoff
            self._note("draw", leaf, failed, known=known, accepted=accepted, cutoff=cutoff)
            if failed is None:
                return True
            if accepted:
                return self._sweep(index)
        return False


def navigate(graph, s, t, attempt, *, bitsource=None, notes=None):
    """Travel under a one-closure-per-route promise, with no public count.

    Deleting the source must leave a connected tree. Direct and parallel
    source links are separate routes. One trial tests a route from the
    source, retracing on failure. A failed trial always discards a new
    physical link, so the map itself supplies a bound on the trial count.
    """
    graph.validate_vertex(s)
    graph.validate_vertex(t)
    if s == t:
        return
    routes = _Routes(graph, s, t, attempt, len(graph.edges))
    layout = _layout(routes)
    rng = SystemRandom() if bitsource is None else bitsource
    bits = _bits(1024 * len(routes.price) ** 2)
    B = _exp(1, bits + 3)
    shift = _exp(Fraction(rng.getrandbits(bits), 1 << bits), bits + 3)
    for unit, bucket in _buckets(routes, min(routes.price.values()), B, shift):
        if _Bucket(routes, layout, bucket, unit * B, rng, bits, notes).search():
            return
    raise ValueError("no surviving route")
