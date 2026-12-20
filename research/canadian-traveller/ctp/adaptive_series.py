"""Online Canadian Traveller policy using one failure history per TTSP round.

All edge statuses come from the physical attempt callback. No input to
this module describes the open route, an offline owner or a future failure.
See paper/history.tex for the strategy and analysis.
"""

from fractions import Fraction
from typing import NamedTuple

from . import series
from .bridge import _Arrived
from .guard import restart
from .series_graph import Prices, decompose, validate


class _Settings(NamedTuple):
    n: int  # B
    quota: int
    rate: int
    bits: int
    grid_bits: int
    scale: Fraction  # L

    @property
    def tiers(self):
        return self.n**2

    def signal(self, denominator, delta):
        """Signal numerator out of M, including clipped and infinite changes."""
        size = 1 << self.bits
        if delta is None or self.rate * delta >= denominator:
            return size
        return -((-size * self.rate * delta) // denominator)


def parameters(k):
    """Use a nonnegative closure bound already truncated to the edge count."""
    if type(k) is not int or k < 0:
        raise ValueError("invalid closure bound")
    size = k + 1
    ell = (2 * size - 1).bit_length()
    scale = Fraction(max(16, ell), 16)
    target = size // (scale**6)
    low, high = 0, 1 << ((target.bit_length() + 4) // 5)
    while high - low > 1:
        mid = (low + high) // 2
        if mid**5 <= target:
            low = mid
        else:
            high = mid
    if low < 2:
        return None
    tiers = low**2
    return _Settings(
        low,
        (size - 1) // tiers + 1,
        8 * ell,
        (size**4 - 1).bit_length(),
        (tiers - 1).bit_length(),
        scale,
    )


class _History:
    def __init__(self, cap, cfg):
        self.sums = [Fraction(0)]
        self.cap = cap
        self.mass = cfg.scale**2 * cfg.n**3

    def record(self, g, nominal, p):
        y = min(self.cap, g + (2 * p - p * p) * nominal)
        self.sums.append(self.sums[-1] + y)
        return y

    def read(self):
        j = 1 << (len(self.sums).bit_length() - 1)
        h = (
            self.cap
            if j == 1
            else (self.sums[j - 1] - self.sums[j // 2 - 1]) / (j // 2)
        )
        return j, h, min(Fraction(1), Fraction(self.mass, j))


class _Window(series._Window):
    """One randomized search. Intervals are half open, independent of prices."""

    def __init__(self, tree, root, rng, quota):
        super().__init__(tree, root, rng)
        self.marks = {}
        self.stop_at = {}
        # The inherited DFS records parents before their children in first.
        for i in reversed(self.first):
            node = tree[i]
            self.stop_at[i] = (
                max(self.stop_at[c] for c in node.children)
                if node.children
                else self.first[i] + 1
            )
        # Descendants of a committed prefix belong to its inner search.
        stack = [root]
        while stack:
            i = stack.pop()
            node = tree[i]
            if node.count == quota:
                self.cuts.add(self.first[i])
                if node.kind == "prefix":
                    continue
            stack.extend(node.children)

    def mark(self, pos, label):
        self.marks[pos] = min(label, self.marks.get(pos, label))

    def choose(self, prices, cap, cfg, estimate):
        """Test each cut before its following price, even before a dead leaf."""
        path = {self.stop: 0}
        eligible = []
        best = None
        end = len(self.order)
        for i, pos in self.first.items():
            node = self.tree[i]
            value = path[node.parent]
            if node.kind != "choice":
                value += prices.cost[node.piece]
            path[i] = value
            if node.kind != "edge":
                continue
            if best is not None and (
                pos in self.cuts
                or (
                    pos in self.marks
                    and self.marks[pos] <= max(Fraction(1, cfg.n), 1 - best / cap)
                )
            ):
                end = pos
                break
            if value < prices.dead and value <= cap:
                eligible.append((pos, value))
                if best is None or value < best:
                    best = value
        if best is None:
            return None
        tolerance = cap / cfg.tiers + max(0, estimate - best) ** 2 / (
            4 * cap * cfg.scale
        )
        return next(
            (pos, value, best, end)
            for pos, value in eligible
            if value <= best + tolerance
        )


class _Traveller(series._Traveller):
    """Keep trees and link counters across rounds. Share the existing pass rule."""

    def travel(self, table, settings):
        self.cfg = settings
        self.prices = Prices(self.g, table)
        root = self.prices.root
        self.trees = {root: series._options(self.prices, root)}
        self.active = []
        self.serial = 0
        grid = 1 << settings.grid_bits
        ratio = Fraction(grid + 1, grid)
        growth = ratio**grid
        self.cap = self.prices.cost[root] * ratio ** self.rng.getrandbits(
            settings.grid_bits
        )

        while self.pos != self.t:
            minimum = self.prices.cost[root]
            if minimum >= self.prices.dead:
                raise ValueError("no surviving route")
            self.note("round", minimum, self.cap)
            if minimum <= self.cap:
                for node in self.active:
                    node.invoked = False
                self.history = _History(self.cap, settings)
                self.margin = self.cap / settings.tiers
                before = len(self.known)
                series._drive(self._network(root))
                value = self.prices.cost[root]
                if (
                    len(self.known) <= before
                    or self.pos != self.s
                    or self.steps
                    or (value < self.prices.dead and value <= self.cap)
                ):
                    raise AssertionError("round failed to progress")
            self.cap *= growth

    def _network(self, piece):
        if (
            self.prices.cost[piece] >= self.prices.dead
            or self.prices.cost[piece] > self.cap
        ):
            self.note("unavailable", piece)
            return False
        return (yield self._search(self.trees[piece], 0))

    def _search(self, tree, root):
        self.serial += 1
        number = self.serial
        point = len(self.steps)
        window = _Window(tree, root, self.rng, self.cfg.quota)
        if self.notes is not None:
            order = tuple(tree[i].piece for i in window.order)
            self.note("search", number, tree[root].piece, point, order)
        while True:
            j, estimate, b = self.history.read()
            choice = window.choose(self.prices, self.cap, self.cfg, estimate)
            if choice is None:
                self.note("exhaust", number)
                return False
            pos, w, q, end = choice
            route = window.route(pos)
            self.note("history", number, j, estimate, b)
            if self.notes is not None:
                self.note(
                    "choose",
                    number,
                    pos,
                    q,
                    w,
                    tuple(sorted(window.cuts)),
                    tuple(tree[i].piece for i in route),
                )
                self.note("window", number, end, tuple(sorted(window.marks.items())))

            if (yield from self._departure(window, number, route, pos, w, end, b)):
                self.note("success", number)
                return True
            self._rewind(point)

    def _direct(self, node, number, stage):
        piece = node.piece
        g = self.prices.cost[piece]
        point = len(self.steps)
        if self.prices.table[piece].start != self.pos or g >= self.prices.dead:
            raise AssertionError("invalid direct crossing")
        edge = self._advance(self.prices.path(piece), stage)
        if edge is None:
            self.note("cross", number, piece, g, stage)
            return True, 0
        self._rewind(point)
        self.prices.delete(edge)
        now = self.prices.cost[piece]
        delta = None if now == self.prices.dead else now - g
        node.count += 1
        self.note("failed", number, piece, g, delta, node.count, stage, edge)
        if node.count == self.cfg.quota:
            self.note("activate", number, piece, node.kind, stage)
            self.active.append(node)
            if now < self.prices.dead:
                self.trees[piece] = series._options(self.prices, piece)
        return False, delta

    def _decision(
        self, window, number, index, pos, x, u, g, accepted, delta, h, tail, b
    ):
        """Use two words per regular failure, including probabilities zero and one."""
        node = window.tree[index]
        cfg = self.cfg
        denominator = min(u + self.margin, h)
        numerator = 0 if tail else cfg.signal(denominator, delta)
        mark_word = 1 + self.rng.getrandbits(cfg.bits)
        label = Fraction(mark_word, 1 << cfg.bits) / b
        marked = label <= 1
        signal = self.rng.getrandbits(cfg.bits) < numerator
        probability = Fraction(numerator, 1 << cfg.bits)
        value = self.history.record(g, u, probability)
        self.note("record", number, value, probability, label, tail, signal)

        active = node.count == cfg.quota
        if marked:
            window.mark(pos, label)
        if active:
            window.cuts.add(window.first[index])
        self.note(
            "decision",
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
        return marked or signal or active

    def _departure(self, window, number, route, pos, w, end, b):
        cfg = self.cfg
        x = u = ordinary = extra = 0
        # Here h is the length hT of the manuscript.
        h = self.cap - w + self.margin
        can_enter = cfg.n * h <= 2 * self.cap and end < len(window.order)
        tail = False
        for offset, index in enumerate(route):
            node = window.tree[index]
            if node.count == cfg.quota:
                return (yield from self._pass(window, number, route, offset))
            if (
                can_enter
                and node.kind == "suffix"
                and window.first[index] < end < window.stop_at[index]
            ):
                tail = True
            # Links are disjoint, so this is still the price at departure.
            original = self.prices.cost[node.piece]
            while True:
                price = self.prices.cost[node.piece]
                if u > x or x + price > self.cap + 2 * self.margin:
                    raise AssertionError("regular budget exceeded")
                ok, delta = self._direct(node, number, "regular")
                if ok:
                    x += price
                    u += original
                    break
                if self._decision(
                    window,
                    number,
                    index,
                    pos,
                    x,
                    u,
                    price,
                    ordinary + extra,
                    delta,
                    h,
                    tail,
                    b,
                ):
                    return False
                if tail:
                    if delta is None or extra + delta > self.margin:
                        self.note("tail_return", number, node.piece)
                        return False
                    extra += delta
                else:
                    ordinary += delta  # A disconnection has already signalled.
                    if ordinary > h:
                        self.note("overflow", number, node.piece, ordinary)
                        return False
        return True


def _execute(graph, s, t, attempt, table, settings, *, k, bitsource=None, notes=None):
    """Use an already validated table. Only tests override the prescribed parameters."""
    traveller = _Traveller(graph, s, t, attempt, k=k, bitsource=bitsource, notes=notes)
    try:
        traveller.travel(table, settings)
    except _Arrived:
        return


def navigate(
    graph, s, t, attempt, *, k=None, expression=None, bitsource=None, notes=None
):
    """Travel on an undirected two-terminal series-parallel network.

    The default public bound is the edge count. The expression, when supplied,
    uses the validated postorder format in ctp.series. For k < 31 after
    truncation, use deterministic restart. Each incident status is requested
    only at a physical endpoint. The theoretical expectation uses independent
    private bits and a fixed hidden set.
    """
    if k is not None and (type(k) is not int or k < 0):
        raise ValueError("invalid closure bound")
    count = len(graph.edges)
    k = count if k is None else min(k, count)
    table = (
        decompose(graph, s, t)
        if expression is None
        else validate(graph, s, t, expression)
    )
    settings = parameters(k)
    if settings is None:
        return restart(graph, s, t, attempt, k=k, bitsource=bitsource, notes=notes)
    return _execute(
        graph, s, t, attempt, table, settings, k=k, bitsource=bitsource, notes=notes
    )
