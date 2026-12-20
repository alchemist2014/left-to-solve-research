"""Online randomized travel on two-terminal series-parallel networks.

An expression is optional. Each row of an explicit one is (kind,u,v,items)
in postorder. An E row names one physical edge. At an S or P row items
lists earlier rows. Series order and all port orientations are from s to t.
Only the operational attempt callback sees edge outcomes.
"""

from fractions import Fraction
from math import isqrt
from typing import NamedTuple

from .bridge import BridgeTraveller, _Arrived
from .guard import restart
from .series_graph import Prices, decompose, validate


class _Settings(NamedTuple):
    n: int  # number of tiers and reciprocal of the accepted increase limit
    quota: int
    rate: int
    bits: int  # M = 2**bits
    mark: int  # mark probability = 2**(-mark)

    def signal(self, cap, delta):
        """Exact numerator out of M, rounded up. None represents disconnection."""
        size = 1 << self.bits
        if delta is None or self.rate * delta >= cap:
            return size
        return -((-size * self.rate * delta) // cap)


def parameters(k):
    """Use the bound already truncated to the number of physical edges."""
    if type(k) is not int or k < 0:
        raise ValueError('invalid closure bound')
    size = k + 1
    ell = (2 * size - 1).bit_length()
    n = isqrt(isqrt(size // (ell * ell)))
    if n < 2:
        return None
    return _Settings(
        n,
        (size + n - 1) // n,
        8 * n * ell,
        (size**4 - 1).bit_length(),
        ((size - 1) // (n * n)).bit_length(),
    )


class _Node:
    __slots__ = ('piece', 'kind', 'parent', 'children', 'count', 'invoked')

    def __init__(self, piece, kind, parent):
        self.piece, self.kind, self.parent = piece, kind, parent
        self.children = []
        self.count = 0
        self.invoked = False


def _options(prices, root):
    """Construct one fixed tree. Unselected series children become links."""
    tree = []

    def add(piece, kind, parent):
        index = len(tree)
        if parent is not None:
            tree[parent].children.append(index)
        tree.append(_Node(piece, kind, parent))
        return index

    jobs = [(root, None)]
    while jobs:
        piece, parent = jobs.pop()
        op, _, _, ids = prices.table[piece]
        if op == 'S':
            spine = max(ids, key=prices.cost.__getitem__)
            j = ids.index(spine)
            for child in ids[:j]:
                parent = add(child, 'prefix', parent)
            for child in reversed(ids[j + 1 :]):
                parent = add(child, 'suffix', parent)
            jobs.append((spine, parent))
        elif op == 'P':
            fork = add(piece, 'choice', parent)
            jobs.extend(
                (child, fork) for child in reversed(ids) if prices.cost[child] < prices.dead
            )
        else:
            add(piece, 'edge', parent)
    return tree


class _Window:
    """A single search, either a fresh tree or a prefix's inner subtree."""

    def __init__(self, tree, root, rng):
        self.tree = tree
        self.stop = tree[root].parent
        self.order = []
        self.first = {}
        self.cuts = set()
        stack = [root]
        while stack:
            i = stack.pop()
            node = tree[i]
            self.first[i] = len(self.order)
            if node.kind == 'edge':
                self.order.append(i)
            elif len(node.children) > 1 and rng.getrandbits(1):
                stack.extend(node.children)
            else:
                stack.extend(reversed(node.children))

    def choose(self, prices, cap, tiers):
        """Earliest minimum tier, starting at the first affordable option."""
        best = None
        for pos, index in enumerate(self.order):
            if best is not None and pos in self.cuts:
                break
            cost = 0
            while index != self.stop:
                node = self.tree[index]
                if node.kind != 'choice':
                    cost += prices.cost[node.piece]
                index = node.parent
            if cost > cap or cost >= prices.dead:
                continue
            tier = -((-cost * tiers) // cap)
            if best is None or tier < best[0]:
                best = tier, pos, cost
                if tier == 1:
                    break
        return best

    def route(self, pos):
        pre, post = [], []
        i = self.order[pos]
        while i != self.stop:
            node = self.tree[i]
            if node.kind == 'prefix':
                pre.append(i)
            elif node.kind != 'choice':
                post.append(i)
            i = node.parent
        return list(reversed(pre)) + post

    def remaining(self, i):
        """Only suffix ancestors remain after a prefix and its inner search."""
        result = []
        i = self.tree[i].parent
        while i != self.stop:
            node = self.tree[i]
            if node.kind == 'suffix':
                result.append(i)
            i = node.parent
        return result


def _drive(search):
    """Evaluate nested searches with explicit continuations, without recursion."""
    calls = [search]
    reply = None
    while calls:
        try:
            child = calls[-1].send(reply)
        except StopIteration as end:
            calls.pop()
            reply = end.value
        else:
            calls.append(child)
            reply = None
    return reply


class _Traveller(BridgeTraveller):
    def travel(self, table, settings):
        self.cfg = settings
        self.prices = Prices(self.g, table)
        self.serial = 0
        while self.pos != self.t:
            self.m = self.prices.cost[self.prices.root]
            if self.m >= self.prices.dead:
                raise ValueError('no surviving route')
            j = 1 + self.rng.getrandbits(settings.bits)
            self.cap = Fraction(self.m << settings.bits, j)
            self.note('round', self.m, self.cap)
            before = len(self.known)
            _drive(self._network(self.prices.root))
            value = self.prices.cost[self.prices.root]
            if (
                len(self.known) <= before
                or self.pos != self.s
                or self.steps
                or (value != self.prices.dead and value <= self.cap)
            ):
                raise AssertionError('round failed to progress')

    def _network(self, piece):
        value = self.prices.cost[piece]
        if value >= self.prices.dead or value > self.cap:
            self.note('unavailable', piece)
            return False
        return (yield self._search(_options(self.prices, piece), 0))

    def _search(self, tree, root):
        self.serial += 1
        number = self.serial
        point = len(self.steps)
        window = _Window(tree, root, self.rng)
        if self.notes is not None:
            order = tuple(tree[i].piece for i in window.order)
            self.note('search', number, tree[root].piece, point, order)
        while True:
            choice = window.choose(self.prices, self.cap, self.cfg.n)
            if choice is None:
                self.note('exhaust', number)
                return False
            tier, pos, price = choice
            route = window.route(pos)
            if self.notes is not None:
                self.note(
                    'choose',
                    number,
                    pos,
                    tier,
                    price,
                    tuple(sorted(window.cuts)),
                    tuple(tree[i].piece for i in route),
                )
            if (yield from self._departure(window, number, pos, route)):
                self.note('success', number)
                return True
            self._rewind(point)

    def _direct(self, node, number, stage):
        """A successful crossing stays on the trail. Failure rewinds only this test."""
        j = node.piece
        g = self.prices.cost[j]
        point = len(self.steps)
        if self.prices.table[j].start != self.pos or g >= self.prices.dead:
            raise AssertionError('invalid direct crossing')
        edge = self._advance(self.prices.path(j), stage)
        if edge is None:
            self.note('cross', number, j, g, stage)
            return True, 0
        self._rewind(point)
        self.prices.delete(edge)
        now = self.prices.cost[j]
        delta = None if now == self.prices.dead else now - g
        node.count += int(4 * g > self.m)
        self.note('failed', number, j, g, delta, node.count, stage, edge)
        if node.count == self.cfg.quota:
            self.note('activate', number, j, node.kind, stage)
        return False, delta

    def _departure(self, window, number, pos, route):
        accepted = x = 0
        cfg = self.cfg
        for offset, index in enumerate(route):
            node = window.tree[index]
            if node.count == cfg.quota:
                return (yield from self._pass(window, number, route, offset))
            while True:
                price = self.prices.cost[node.piece]
                if (x + price) * cfg.n > self.cap * (cfg.n + 1):
                    raise AssertionError('regular budget exceeded')
                ok, delta = self._direct(node, number, 'regular')
                if ok:
                    x += price
                    break
                numerator = cfg.signal(self.cap, delta)
                marked = self.rng.getrandbits(cfg.mark) == 0
                signal = self.rng.getrandbits(cfg.bits) < numerator
                active = node.count == cfg.quota
                if marked:
                    window.cuts.add(pos)
                if active:
                    window.cuts.add(window.first[index])
                self.note(
                    'decision',
                    number,
                    node.piece,
                    x,
                    accepted,
                    numerator,
                    marked,
                    signal,
                    active,
                    window.first[index],
                )
                if marked or active or signal:
                    return False
                accepted += delta
                if accepted * cfg.n > self.cap:
                    self.note('overflow', number, node.piece, accepted)
                    return False
        return True

    def _pass(self, window, number, route, offset):
        """Complete active searches once, retaining only actual open crossings."""
        tree = window.tree
        index = route[offset]
        first = tree[index]
        self.note('pass', number, first.piece)
        if first.kind == 'prefix':
            remain = window.remaining(index)
        else:
            remain = route[offset + 1 :]
        subtotal = 0
        for j, i in enumerate([index, *remain]):
            node = tree[i]
            while node.count < self.cfg.quota:
                g = self.prices.cost[node.piece]
                if g >= self.prices.dead or g > self.cap:
                    self.note('unaffordable', number, node.piece)
                    return False
                ok, _ = self._direct(node, number, 'pass')
                if ok:
                    subtotal += g
                    if subtotal > self.cap and j < len(remain):
                        self.note('retire', number, node.piece, subtotal)
                        return False
                    break
            else:
                if node.invoked:
                    raise AssertionError('active link requested twice')
                node.invoked = True
                self.note('invoke', number, node.piece, subtotal)
                if not (yield self._network(node.piece)):
                    return False
                if node.kind == 'prefix':
                    self.note('inner', number, node.piece)
                    if not (yield self._search(tree, node.children[0])):
                        return False
                subtotal = 0
        return True


def _execute(graph, s, t, attempt, table, settings, *, k, bitsource=None, notes=None):
    """Run an already validated table. Restricted overrides are used in tests."""
    traveller = _Traveller(graph, s, t, attempt, k=k, bitsource=bitsource, notes=notes)
    try:
        traveller.travel(table, settings)
    except _Arrived:
        return


def navigate(graph, s, t, attempt, *, k=None, expression=None, bitsource=None, notes=None):
    """Travel online on a TTSP graph. The default public bound is the edge count.

    Settings follow the series draft. For small k the proof uses deterministic
    restart. The distance bound concerns expectation against a fixed hidden set.
    """
    if k is not None and (type(k) is not int or k < 0):
        raise ValueError('invalid closure bound')
    count = len(graph.edges)
    k = count if k is None else min(k, count)
    table = decompose(graph, s, t) if expression is None else validate(graph, s, t, expression)
    settings = parameters(k)
    if settings is None:
        return restart(graph, s, t, attempt, k=k, bitsource=bitsource, notes=notes)
    return _execute(graph, s, t, attempt, table, settings, k=k, bitsource=bitsource, notes=notes)
