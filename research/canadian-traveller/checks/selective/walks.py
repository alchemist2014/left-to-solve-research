"""Exact fresh-coin tree check for small fixed-cap routing instances.

At each call to the random source derive the bin lengths again from the
manuscript parameters. Execute both ends of every bin on each full tape.
Reference distances use Floyd-Warshall. A replay sees only local outcomes.
"""

from collections import Counter
from fractions import Fraction as F
from math import floor, inf

from ctp.selective import SelectiveTraveller
from ctp.sim import World
from ..exhaustive import distances
from .params import (
    BETA,
    C0,
    C1,
    M0,
    M1,
    MODES,
    N,
    NOUT,
    P,
    QTAIL,
    R,
    SIG,
    T0,
    X,
    Z,
    require,
)

PUBLIC = F(13892500, N)
MIXES = (BETA, PUBLIC)


def bins(note, enabled):
    """Exclusive integer endpoints independently of the online Rules class."""
    _, c, _, m, _, j, A = MODES[enabled]
    if note[:2] == ("draw", "ordinary"):
        return int(N * m), N
    if note[:2] == ("draw", "further"):
        return int(N * SIG), N
    if note[:2] == ("blocked", "reverse"):
        return 1, 2
    if note[:2] == ("draw", "chain"):
        return min(N, floor(N * (A - QTAIL) / (1 - note[2]))), N
    if note[:2] == ("draw", "order"):
        price = note[2]
        reserve = R if enabled else 0
        M = F(floor(N * (c - reserve) / (price - reserve)), N)
        return floor(2**32 * j * (1 - M) / (1 - j)), int(2**32 * M), 2**32
    raise ArithmeticError(("unexplained draw", note))


def mix(b, on, off):
    return b * on + (1 - b) * off


def covering(cap, opt, xy, b):
    """The terminal price, including its sharper small-edge terms."""
    value = F(cap)
    for x, _ in xy.values():
        if x <= X * opt:
            fee = b * Z * cap - (3 * b / 2 - 1) * x
        else:
            w = x if x <= P * cap else 0
            fee = mix(b, max(C1 * cap, w), max(C0 * cap, w))
        value += 2 * fee
    return value


def predecessor(cap, opt, xy, b):
    """Conditional two-cap table evaluated at original, unclipped prices."""
    cap = F(cap)
    top, bottom = C1 * cap / P, C0 * cap / P
    low = mix(b, top, bottom)
    value = cap / P

    def T(w):
        return max(low, (cap + w) / 2) if w <= Z * cap else cap

    def clip(w):
        return min(opt, max(P * opt, w))

    for x, y in xy.values():
        if x <= X * opt:
            fee = b * Z * cap / P - (3 * b / 2 - 1) * x
        elif x > cap:
            fee = low
        else:
            if y > cap:
                fee = mix(b, T(x), cap)
            else:
                base = max(low, F(x + y, 2)) if x <= Z * cap else y
                enabled = mix(M1, T(y), base)
                if y > T0 * cap:
                    A = cap - max(0, (2 * P + 2 * C1 - 1) * cap - x - y) / F(2)
                    enabled = max(enabled, mix(NOUT, A, max(low, x)))
                fee = mix(b, enabled, mix(M0, cap, max(low, y)))
            if clip(y) - clip(x) <= F(".067") * opt:
                fee += mix(b, max(top, x), max(bottom, x)) - max(low, x)
        value += 2 * fee
    return value


class Pending(Exception):
    """Reached the next conditional draw on a partial tape."""


DECISIONS = {
    "ordinary": ("split", 3, (True, False)),
    "order": ("order", 3, ("inner", "force", "outer")),
    "chain": ("chain-test", 1, (True, False)),
    "further": ("further", 2, (True, False)),
    "reverse": ("validation", 1, (True, False)),
}


class Tape:
    def __init__(self, notes, enabled, choices, replay):
        self.notes, self.enabled = notes, enabled
        self.choices, self.index, self.replay = choices, -1, replay
        self.expect = []

    def verify(self):
        for i, tag, column, answer in self.expect:
            require(i < len(self.notes), "missing decision note")
            event = self.notes[i]
            require(
                event[0] == tag and len(event) > column and event[column] == answer,
                ("unexpected decision", event, tag, answer),
            )

    def getrandbits(self, width):
        i = self.index
        self.index += 1
        if i == -1:
            require(self.notes[-1][0] == "phase" and width == 24, "expected phase draw")
            # Left endpoints at the count-free setting. Right at the public one.
            if self.replay:
                return int(PUBLIC * N) - 1 if self.enabled else N - 1
            return 0 if self.enabled else int(BETA * N)
        ends = bins(self.notes[-1], self.enabled)
        require(1 << width == ends[-1], "wrong draw width")
        require(all(a < b for a, b in zip((0,) + ends[:-1], ends)), "empty coin bin")
        if i == len(self.choices):
            require(not self.replay, "unexpected draw on replay")
            raise Pending(ends)
        digit = self.choices[i]
        require(0 <= digit < len(ends), "invalid bin digit")
        tag, column, values = DECISIONS[self.notes[-1][1]]
        self.expect.append((len(self.notes), tag, column, values[digit]))
        if self.replay:
            return ends[digit] - 1
        return ends[digit - 1] if digit else 0


def _events(stats, notes):
    for tag, *data in notes:
        if tag == "order":
            stats[f"order_{data[2]}"] += 1
            stats[f"round_{data[0]}"] += 1
            stats["no_split"] += not data[1]
        if tag == "blocked":
            stats[f"failed_{data[0]}"] += 1
        if tag == "response":
            stats[f"reply_{data[0]}"] += 1
            stats["reverse_reply"] += data[2] is not None
            stats["later_reply"] += not data[1]
        if tag in (
            "split",
            "limit",
            "further",
            "chain-test",
            "validation",
            "retry",
            "shortcut",
            "spill",
            "backup",
            "altered",
        ):
            stats[tag] += 1


def _leaf(g, s, t, closed, opt, initial, cap, on, choices, stats):
    world = World(g, s, t, closed)
    tape = Tape(world.notes, on, choices, False)
    tr = SelectiveTraveller(g, s, t, world.attempt, bitsource=tape, notes=world.notes)
    tr.known.update(initial)
    reached = tr.phase(cap)
    tape.verify()
    require(tape.index == len(choices), "unused bin digit")
    require(world.notes[1] == ("returns", on), "wrong mode")
    pos, cost, seen = s, 0, set(initial)
    for e, opened in world.log:
        u, v, d = g.edges[e]
        require(pos in (u, v) and pos != t and e not in seen, "invalid step")
        require(opened == (e not in closed), "invalid status")
        if opened:
            pos = u if pos == v else v
            cost += d
        else:
            seen.add(e)
    require(
        (pos, cost, seen) == (world.position, world.length, tr.known), "bad final state"
    )
    require(pos == (t if reached else s) == tr.pos, "wrong end vertex")
    if reached:
        require(cost >= opt, "walk below offline distance")
    else:
        require(opt > cap and not tr.steps and seen != initial, "no progress")
        require(distances(g.n, g.edges, seen)[0][s][t] > cap, "skipped viable cap")
    require(
        cost <= cap * (2 * (len(seen) - len(initial)) + int(reached)), "pathwise price"
    )

    events, log = [], iter(world.log)

    def attempt(e):
        edge, success = next(log, (None, None))
        require(edge == e, ("replay divergence", e, edge))
        return success

    other = Tape(events, on, choices, True)
    replay = SelectiveTraveller(
        g, s, t, attempt, bitsource=other, notes=events, k=len(g.edges)
    )
    replay.known.update(initial)
    require(replay.phase(cap) == reached, "arrival differs on replay")
    other.verify()
    require(next(log, None) is None and other.index == tape.index, "unused tape")
    require(events == world.notes and replay.known == seen, "notes or outcomes changed")
    stats["replays"] += 1
    stats["leaves"] += 1
    stats["steps"] += len(world.log)
    stats["early"] += reached and opt > cap
    _events(stats, world.notes)
    return reached, cost, frozenset(seen)


def tree(g, s, t, closed, opt, initial, cap, stats):
    """Conditional outcome distributions for enabled and disabled phases."""
    stats["phases"] += 1
    for on in (True, False):
        leaves = Counter()
        todo = [((), F(1))]
        while todo:
            choices, prob = todo.pop()
            try:
                leaf = _leaf(g, s, t, closed, opt, initial, cap, on, choices, stats)
                leaves[leaf] += prob
            except Pending as request:
                stats["nodes"] += 1
                (ends,) = request.args
                lo = 0
                for i, hi in enumerate(ends):
                    todo.append((choices + (i,), prob * F(hi - lo, ends[-1])))
                    lo = hi
        require(sum(leaves.values()) == 1, "branch mass")
        yield leaves


def expected(leaves):
    return sum(p * cost for (_, cost, _), p in leaves.items())


def audit_case(g, s, t, closed, cap, initial, stats):
    """Check a terminal phase or its predecessor and every needed continuation."""
    cap = F(cap)
    require(initial <= closed and s != t and cap > 0, "invalid input")
    matrix, never = distances(g.n, g.edges, closed)
    opt = matrix[s][t]
    d = distances(g.n, g.edges, initial)[0][s][t]
    require(
        P * cap < d <= cap and opt < never, "need executable cap and finite distance"
    )
    xy = {
        e: sorted(
            inf if matrix[s][v] == never else matrix[s][v] for v in g.edges[e][:2]
        )
        for e in closed - initial
    }
    stats["starts"] += 1
    stats["preknown"] += bool(initial)
    trees = list(tree(g, s, t, closed, opt, initial, cap, stats))

    def terminal(trees, limit, prices):
        costs = [expected(branch) for branch in trees]
        answer = {}
        for b in (F(0), F(1), *MIXES):
            actual = mix(b, *costs)
            budget = covering(limit, opt, prices, b)
            require(opt <= actual <= budget, ("cover", b, actual, budget))
            answer[b] = (actual, budget)
        return answer

    if opt <= cap:
        stats["terminal"] += 1
        return terminal(trees, cap, xy)
    if opt > cap / P:
        stats["earlier"] += 1
        return {}
    stats["paired"] += 1
    tails = {}
    for branch in trees:
        for arrived, _, known in branch:
            if arrived or known in tails:
                continue
            stats["followed"] += 1
            future = list(tree(g, s, t, closed, opt, known, cap / P, stats))
            prices = {e: xy[e] for e in closed - known}
            tails[known] = terminal(future, cap / P, prices)

    def combine(branch, b):
        return sum(
            p * (cost + (0 if arrived else tails[known][b][0]))
            for (arrived, cost, known), p in branch.items()
        )

    answer = {}
    for b in MIXES:
        actual = mix(b, combine(trees[0], b), combine(trees[1], b))
        budget = predecessor(cap, opt, xy, b)
        require(opt <= actual <= budget, ("predecessor", b, actual, budget))
        answer[b] = (actual, budget)
    return answer
