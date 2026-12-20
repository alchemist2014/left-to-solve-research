"""Independent reconstruction of finite route-count decisions on binary trees.

The oracle sees the whole hidden world. It predicts the random tape, walk
and trace from the fixture routes, without calling any navigation helpers.
Only verify() passes the public graph and an attempt callback to the policy.
"""

from collections import Counter, defaultdict, deque
from dataclasses import dataclass, field
from fractions import Fraction as F
from functools import cache
from itertools import product
import json

from checks.apex.oracle import Case, Tree, grid, shapes
from ctp.graph import Graph
from ctp.sim import World, audit
from ctp.size import navigate


@dataclass
class Trace:
    narrow: bool
    antichain: bool
    draws: list = field(default_factory=list)
    notes: list = field(default_factory=list)
    log: list = field(default_factory=list)
    counts: Counter = field(default_factory=Counter)
    cost: F = F(0)


@cache
def _paths(tree):
    # Name paths by their set of descending leaves. Only reduced binary
    # trees are used in this panel, so this ID is unambiguous.
    branches = defaultdict(list)
    for e, (_, v) in enumerate(tree.roads):
        branches[v].append(e)
    light = set()
    for pair in branches.values():
        if len(pair) == 1:
            continue
        a, b = pair
        assert a < b
        light.add(a if len(tree.desc[a]) < len(tree.desc[b]) else b)
    chains = []
    owner = {}
    for route in tree.paths:
        tops = [frozenset(range(len(tree.paths)))]
        for edge in reversed(route):
            if edge in light:
                tops.append(tree.desc[edge])
            owner[edge] = tops[-1]
        chains.append(tuple(tops))
    return tuple(chains), owner


def _up(value, degree):
    z = F(1)
    while z**degree < value:
        z *= 2
    while (z / 2) ** degree >= value:
        z /= 2
    return z


def _loss(notes, q):
    return sum(max(0, q - row["minimum"]) ** 2 for row in notes)


def _veto(notes, pos, z, G):
    # All active pilot fixtures use the W=1 ticket.
    for rec in notes:
        v = z - rec["minimum"]
        if v > 0:
            fore = sum(row["minimum"] <= z - v and row["position"] < pos for row in notes)
            middle = sum(z - v < row["minimum"] <= z for row in notes)
            if fore > middle and v**2 * fore > 2 * G:
                return True
    return False


def _window(notes, live, pos, prices, general, G, J):
    # Look at every earlier anchor independently. A potential stop counts
    # only when there was already a live route strictly to its left.
    stop = len(prices)
    for rec in notes:
        marker = rec["marker"]
        if marker <= pos[live[0]]:
            continue
        q = min(prices[x] for x in live if pos[x] < marker)
        if not general or (1 << 50) * (G + _loss(notes, q)) <= (1 << J) * G:
            stop = min(stop, marker)
    return tuple(x for x in live if pos[x] < stop)


def _increments(notes, q, B, K, G, depth, weight, Q, small, general):
    count = Q / depth
    if small is not None:
        return min(B, q + small), count, 0, 1, False
    epoch = 1
    while 2 * epoch <= 1 + len(notes):
        epoch *= 2
    last = notes[epoch // 2 - 1 : epoch - 1] if epoch > 1 else []
    mean = sum(row["minimum"] for row in last) / len(last) if last else 1
    h = depth * weight
    eta = h * _up(F(K, epoch), 2) / Q**3
    sigma = Q / (h * _up(F(K, epoch), 4))
    distance = abs(q - mean)
    threshold = 0
    delta = eta
    banded = sigma * distance**2 >= eta
    if banded:
        j = 0
        while sigma * distance**2 >= eta * 4 ** (j + 1):
            j += 1
        scale = sigma * F(1, 2 ** (j // 2))
        delta = min(distance / 2, eta + scale * distance**2)
        if scale * weight * 2**80 >= 1:
            threshold = scale * weight * 2**80 * distance**2
    T = min(B, q + delta)
    multiplier = (G + _loss(notes, T)) / G if general else 1
    return T, count * multiplier, threshold * multiplier, mean, banded


def _move(world, x, trace):
    f = world.owner[x]
    route = world.tree.paths[x]
    if f is None:
        trace.log.extend((e, True) for e in route)
        trace.cost += world.prices[x]
    else:
        prefix = route[: route.index(f)]
        trace.log.extend((e, True) for e in prefix)
        trace.log.append((f, False))
        trace.log.extend((e, True) for e in reversed(prefix))
        trace.cost += 2 * sum(world.roads[e][2] for e in prefix)
    return f


def expect(world, mask, *, pilot=False, antichain=False, narrow=False, shift=0, mixture=0):
    """Repeat one reversal mask across buckets. All drawn labels are minimal."""
    tree, K, M, U = world.tree, world.K, len(world.raw), world.M
    chains, owner = _paths(tree)
    order = tree.order(mask)
    pos = {x: i for i, x in enumerate(order)}
    bits = [(1, mask >> j & 1) for j in range(tree.branches)]
    assert 0 <= mask < 1 << tree.branches
    general = not (narrow or antichain)
    assert not pilot or general
    if antichain:
        assert all(len(world.closed.intersection(path)) <= 1 for path in tree.paths)
    result = Trace(narrow, antichain)
    remaining = set(order)
    width = U.bit_length() - 1
    B = grid(U, shift)[0]
    depth = M.bit_length()
    eps = max(world.raw) - 1
    if narrow:
        tiny = K * depth * eps < 1
        if not tiny and not antichain:
            result.draws.append((width, mixture))
        if tiny or (not antichain and mixture < 8 * U * eps):
            result.counts["dfs"] += 1
            result.draws.extend(bits)
            for x in order:
                if x in remaining:
                    f = _move(world, x, result)
                    if f is None:
                        return result
                    remaining.difference_update(tree.desc[f])
            raise AssertionError("no path in an open world")
    else:
        depth = min(depth, K)
    J = ((2 * K) ** 12 - 1).bit_length()
    weight = J if general else 1
    Q = _up(K * eps * depth, 3) if narrow else _up(F(K * depth**2, weight), 5)
    G = 2**128 * Q
    result.draws.append((width, shift))

    def interval(group):
        return (min(map(pos.get, group)), max(map(pos.get, group)))

    for members, prices in world.buckets(shift):
        if not members & remaining:
            continue
        small = eps * min(prices) / Q if narrow else None
        result.draws.extend(bits)
        result.counts["buckets"] += 1
        if general:
            result.draws.append((30, 0 if pilot else 1))
            if pilot:
                n = ((M + 1) * (K + 1) ** 5 - 1).bit_length()
                result.draws.extend(((J, 2**J - 1), (n, 31 * 2 ** (n - 5))))
                z = 1 + (B - 1) * F(31, 32)
        history, credits = [], defaultdict(list)
        while members & remaining:
            live = [x for x in order if x in members and x in remaining]
            window = _window(history, live, pos, prices, general, G, J)
            if len(window) < len(live):
                result.counts["shortened"] += 1
            q = min(prices[x] for x in window)
            T, count, loss, mean, band = _increments(
                history, q, B, K, G, depth, weight, Q, small, general
            )
            if band:
                result.counts["quadratic_band"] += 1
            y = next(x for x in window if prices[x] <= T)
            base, h = y, None
            for head in chains[y]:
                samples = credits[head]
                if (count >= 1 and len(samples) < count) or sum(samples) < loss:
                    base = min((x for x in window if x in head), key=prices.__getitem__)
                    h = head
                    break
            x = base
            switched = False
            if pilot and prices[base] < z:
                first = next(x for x in live if prices[x] <= z)
                if not _veto(history, pos[first], z, G):
                    x = first
                    switched = True
                    result.counts["pilots"] += 1
                    result.counts["changed"] += x != base
            f = _move(world, x, result)
            if f is None:
                return result
            if general:
                result.draws.append((J, 0))
            group = tree.desc[f]
            m = min(prices[v] for v in group & remaining)
            remaining.difference_update(group)
            awarded = h is not None and prices[x] <= T
            if awarded:
                credits[h].append((prices[x] - mean) ** 2)
                result.counts["credits"] += 1
                if owner[f] != h:
                    result.counts["other_owner"] += 1
            row = dict(
                edge=tree.paths[x][0],
                failure=f,
                position=pos[x],
                price=prices[x],
                q=q,
                minimum=m,
                cutoff=T,
                pilot=switched,
                marker=interval(h)[0] if awarded else pos[x],
                credit=interval(h) if awarded else None,
                owner=interval(owner[f]),
            )
            if any(row["marker"] == old["marker"] for old in history):
                result.counts["coincident"] += 1
            history.append(row)
            result.notes.append(row)
    raise AssertionError("fixture has no open route")


class Tape:
    def __init__(self, draws):
        self.pending = deque(draws)

    def getrandbits(self, width):
        assert self.pending
        needed, value = self.pending.popleft()
        assert width == needed and 0 <= value < 1 << needed
        return value


def verify(world, trace):
    """Run the implementation on the predicted tape and compare all reports."""
    graph = Graph(world.tree.vertices, world.roads)
    tape = Tape(trace.draws)
    actual = World(graph, 0, 1, world.closed)
    navigate(
        graph,
        0,
        1,
        actual.attempt,
        k=world.k,
        notes=actual.notes,
        bitsource=tape,
        mode="narrow" if trace.narrow else "wide",
        antichain=trace.antichain,
    )
    assert not tape.pending
    assert actual.log == trace.log
    assert actual.notes == trace.notes, (actual.notes, trace.notes)
    assert actual.length == audit(graph, 0, 1, world.closed, actual.log)
    assert F(actual.length, graph.scale) == trace.cost
    return trace.counts + Counter(
        walks=1,
        actions=len(trace.log),
        failures=sum(not x for _, x in trace.log),
        draws=len(trace.draws),
        bits=sum(w for w, _ in trace.draws),
    )


def additional():
    """Larger public k can trigger a changed pilot choice and quadratic bands."""
    # A unary stem is a physical path shared by every route. It raises
    # the available edge count without altering the three leaf orders.
    stem = ((), ((), ()))
    for _ in range(11):
        stem = (stem,)
    tree = Tree(stem)
    assert len(tree.roads) == 15
    pilots = Counter()
    for closed in tree.worlds():
        for mask in range(4):
            for lengths in ((2, F(3, 2), 1), (1, F(3, 2), 2)):
                case = Case(tree, lengths, closed, k=15)
                pilots.update(verify(case, expect(case, mask, pilot=True)))
    assert pilots["changed"] and pilots["coincident"]

    shape = ()
    for _ in range(7):
        shape = ((), shape)
    tree = Tree(shape)
    boundary = Counter()
    closed = {path[0] for path in tree.paths[:3]}
    for q in (F(3, 2), F(3, 2) - F(1, 2**180)):
        case = Case(tree, (1, F(8, 5), q, q, *([F(9, 4)] * 4)), closed, k=7)
        for mask in range(128):
            trace = expect(case, mask, antichain=True)
            if mask == 0:
                assert trace.notes[1]["credit"] == ((0, 7) if q == F(3, 2) else (1, 1))
            boundary.update(verify(case, trace))
    assert boundary["quadratic_band"]
    return dict(stem=pilots, variance=boundary)


def panel():
    def binary(node):
        return not node or (len(node) == 2 and all(map(binary, node)))

    totals = defaultdict(Counter)
    sizes = Counter()
    for n in (2, 3, 4):
        for shape in filter(binary, shapes(n)):
            tree = Tree(shape)
            sizes["shapes"] += 1
            for closed in tree.worlds():
                promise = all(len(closed.intersection(x)) <= 1 for x in tree.paths)
                for prices in product((1, F(7, 4)), repeat=n):
                    case = Case(tree, prices, closed)
                    thin = Case(tree, tuple(1 if v == 1 else F(11, 10) for v in prices), closed)
                    sizes["priced_worlds"] += 1
                    for mask in range(1 << tree.branches):
                        sizes["orders"] += 1
                        for name, p in (("wide", False), ("pilot", True)):
                            totals[name].update(verify(case, expect(case, mask, pilot=p)))
                        if promise:
                            totals["wide_promise"].update(
                                verify(case, expect(case, mask, antichain=True))
                            )
                        # The narrow panel uses a shifted grid, small spread and last
                        # mixture ticket. The antichain rule skips the mixture entirely.
                        for assumed in (False, True) if promise else (False,):
                            sample = expect(
                                thin,
                                mask,
                                narrow=True,
                                antichain=assumed,
                                shift=thin.M - 1,
                                mixture=thin.M - 1,
                            )
                            which = "narrow_promise" if assumed else "narrow"
                            totals[which].update(verify(thin, sample))
    assert sizes == {"shapes": 4, "priced_worlds": 1412, "orders": 10872}
    assert totals["wide_promise"]["walks"] == 5400
    assert totals["pilot"]["pilots"] and totals["narrow"]["buckets"]
    return dict(
        panel=sizes, runs=totals, overall=sum(totals.values(), Counter()), additional=additional()
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run size checks with assertions enabled")
    print(json.dumps(panel(), indent=2, sort_keys=True))
