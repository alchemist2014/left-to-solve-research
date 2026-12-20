"""Offline, exact trial oracle. No dependency on the production navigation code.

A test fixture starts from a virtual leaf tree and its complete route prices.
It supplies the physical map to the implementation. Here we obtain leaf order
by sorting paths, and materialize each probe directly from its route.
"""
from dataclasses import dataclass, field
from fractions import Fraction as F
from functools import cache, lru_cache
from math import ceil, factorial


LEAF = ()
B = F(1, 2**84)


@cache
def shapes(n):
    """Unordered rooted trees with n leaves and no unary interior vertices."""
    if n == 1:
        return (LEAF,)

    def parts(total, minimum=1):
        if total == 0:
            yield ()
        for size in range(minimum, min(n - 1, total) + 1):
            for tail in parts(total - size, size):
                for child in shapes(size):
                    yield (child,) + tail

    return tuple(sorted({tuple(sorted(children)) for children in parts(n)}))


class Tree:
    """Road IDs in preorder. Each path begins with a distinct source link."""

    def __init__(self, shape):
        roads, paths, branch = [], [], {}
        vertices = 2

        def visit(node, v, tail):
            nonlocal vertices
            if len(node) > 1:
                branch[v] = len(branch)
            for child in node:
                e = len(roads)
                if child:
                    u = vertices
                    vertices += 1
                    roads.append((u, v))
                    visit(child, u, (e,) + tail)
                else:
                    roads.append((0, v))
                    paths.append((e,) + tail)

        visit(shape, 1, ())
        self.roads = tuple(roads)
        self.paths = tuple(paths)
        self.branches = len(branch)
        self.vertices = vertices
        self.signs = tuple(1 << branch[v] if v in branch else 0 for _, v in roads)
        leaves = [[] for _ in roads]
        for x, path in enumerate(paths):
            for e in path:
                leaves[e].append(x)
        self.desc = tuple(frozenset(group) for group in leaves)
        self.anc = tuple(paths[group[0]][paths[group[0]].index(e)+1:]
                         for e, group in enumerate(leaves))
        self._orders = {}

    def order(self, mask):
        if mask not in self._orders:
            def key(x):
                return tuple(-e if self.signs[e] & mask else e
                             for e in reversed(self.paths[x]))
            self._orders[mask] = tuple(sorted(range(len(self.paths)), key=key))
        return self._orders[mask]

    def worlds(self):
        """All closure sets leaving a route, including redundant closures."""
        for bits in range(1 << len(self.roads)):
            closed = frozenset(e for e in range(len(self.roads)) if bits >> e & 1)
            if any(closed.isdisjoint(path) for path in self.paths):
                yield closed

    def roads_at(self, prices):
        # Alternate endpoint conventions to exercise walking in both senses.
        tail = F(min(prices), 2 * len(self.roads))
        cost = [tail] * len(self.roads)
        for price, route in zip(prices, self.paths, strict=True):
            cost[route[0]] = price - tail * (len(route) - 1)
        return tuple((v, u, cost[e]) if e % 2 else (u, v, cost[e])
                     for e, (u, v) in enumerate(self.roads))


class Case:
    """A feasible world with k > 0. The default k is max(1, |closed|)."""

    def __init__(self, tree, prices, closed, k=None):
        self.tree = tree
        self.prices = tuple(map(F, prices))
        self.closed = frozenset(closed)
        self.k = max(1, len(closed)) if k is None else k
        if self.k < max(1, len(self.closed)):
            raise ValueError('oracle requires a positive feasible budget')
        self.K = min(self.k, len(tree.roads)) + 1
        self.Q = next(q for q in range(1, self.K + 1) if q**3 >= self.K)
        self.M = 1 << (self.K**2 - 1).bit_length()
        self.roads = tree.roads_at(self.prices)
        self.owner = tuple(next((e for e in route if e in self.closed), None)
                           for route in tree.paths)
        cheapest = {}
        for x in sorted(range(len(prices)), key=self.prices.__getitem__):
            cheapest.setdefault(self.owner[x], x)
        self.witness = cheapest.pop(None)
        self.best = cheapest
        smallest = min(self.prices)
        self.raw = tuple(p / smallest for p in self.prices)
        self.bands = {}

    def buckets(self, shift):
        """Sweep consecutive [a, a*base) intervals using the finite Taylor shift."""
        if shift not in self.bands:
            base, z = grid(self.M, shift)
            lower = z / base if shift else F(1)
            groups = []
            while lower <= max(self.raw):
                top = lower * base
                members = frozenset(x for x, p in enumerate(self.raw) if lower <= p < top)
                if members:
                    groups.append((members, tuple(p/lower for p in self.raw)))
                lower = top
            self.bands[shift] = groups
        return self.bands[shift]


@cache
def grid(M, shift):
    def series(x):
        return sum(x**i / factorial(i) for i in range(M.bit_length()+3))
    return series(F(1)), series(F(shift, M))


@dataclass(frozen=True)
class Pilot:
    i: int = 1
    j: int = 0
    ell: int | None = None
    location: F = F(31, 32)
    last: bool = False


@dataclass(frozen=True)
class Plan:
    """Label draws are indexed by the failed road and default to the maximum."""
    mode: str = 'main'
    shift: int = 0
    mixture: int = 0
    reversals: tuple = ()
    pilot: Pilot | None = None
    labels: dict = field(default_factory=dict)


@cache
def categorical(K, Q, leaves, pilot):
    """Encode the specified outcome by adding exact categorical masses."""
    height = ((2*K)**6 - 1).bit_length()
    scales = (3*Q - 1).bit_length()
    draws = []

    def choose(options, wanted):
        bits = max(n for _, n in options)
        first = 0
        for value, n in options:
            end = first + (1 << (bits-n))
            if value == wanted:
                draws.append((bits, end-1 if pilot.last else first))
                return
            first = end
        if wanted is not None or first >= 1 << bits:
            raise ValueError('not a pilot outcome')
        draws.append((bits, (1 << bits) - 1))

    types = [((i, j), 48 + i//2 + j//128)
             for i in range(1, height+1) for j in range(scales+1)]
    choose(types, (pilot.i, pilot.j) if pilot else None)
    if pilot is not None:
        choose([(ell, ceil(F(9*ell, 8))+2) for ell in range(height+1)], pilot.ell)
        bits = ((leaves+1)*(K+2)*K**2 - 1).bit_length()
        raw = pilot.location * (1 << bits)
        if int(raw) != raw or not 0 <= raw < (1 << bits):
            raise ValueError('pilot price off grid')
        draws.append((bits, int(raw)))
    return tuple(draws)


def mass(history, q):
    return sum((q-t.m)**2 for t in history if t.m < q)


@lru_cache(maxsize=8192)
def label_test(label, a, d):
    """Clear the 1/64 and 9/8 powers in the blocking inequality."""
    return label <= B and (label/B)**64 * F(a)**72 * d <= 1


def blocks(label, q, old, past, Q):
    return label_test(label, 1 + F(past, Q), max(1, (q-old)*Q))


def vetoes(records, first, z, weight, Q):
    """Return every witnessing difference using all prior records for I."""
    witnesses = set()
    for m in {m for _, m in records if m < z}:
        before = sum(pos < first and value <= m for pos, value in records)
        middle = sum(m < value <= z for _, value in records)
        if before > middle and before * (z-m)**2 * weight > 2*Q:
            witnesses.add(z-m)
    return witnesses


@dataclass
class Trial:
    x: int
    f: int | None
    q: F
    blocker: int | None
    ordinary: F
    cutoff: F
    final: F
    veto: frozenset
    epoch: int
    first: int | None = None
    m: F | None = None
    owner: int | None = None
    label: F | None = None


@dataclass
class Bucket:
    order: tuple
    members: frozenset
    prices: tuple
    z: F | None = None
    weight: F | None = None
    width: F | None = None
    trials: list = field(default_factory=list)


@dataclass
class Trace:
    mode: str
    draws: list = field(default_factory=list)
    log: list = field(default_factory=list)
    notes: list = field(default_factory=list)
    cost: F = F(0)
    buckets: list = field(default_factory=list)


def choose_main(case, bucket, live):
    """Compute all potential barriers, then take the least eligible position."""
    hist, p = bucket.trials, bucket.prices
    pos = {x: i for i, x in enumerate(bucket.order)}
    ranked = sorted(live, key=pos.get)
    barriers = {}
    for t in hist:
        prefix = [x for x in ranked if pos[x] < pos[t.x]]
        if prefix:
            q = min(p[x] for x in prefix)
            if blocks(t.label, q, t.q, mass(hist, q), case.Q):
                barriers[pos[t.x]] = t.f
    stop = min(barriers, default=len(pos))
    window = [x for x in ranked if pos[x] < stop]
    q = min(p[x] for x in window)
    level = (len(hist) + 1).bit_length()-1
    n = 1 << level
    past = hist[n//2-1:n-1] if n > 1 else []
    mean = sum(t.m for t in past)/len(past) if past else 1
    eta = F(1, 1 << (2*level//3))
    cutoff = q + eta + ((q-mean)**2 + F(mass(hist, q), case.K))/2**30
    ordinary = next(p[x] for x in window if p[x] <= cutoff)
    final, veto, first = cutoff, set(), None
    if bucket.z is not None and bucket.z - bucket.width <= ordinary < bucket.z:
        first = next(pos[x] for x in ranked if p[x] <= bucket.z)
        records = [(pos[t.x], t.m) for t in hist]
        veto = vetoes(records, first, bucket.z, bucket.weight, case.Q)
        if not veto:
            final = max(final, bucket.z)
    x = next(x for x in window if p[x] <= final)
    return Trial(x, case.owner[x], q, barriers.get(stop), ordinary, cutoff,
                 final, frozenset(veto), n, first=first)


def choose_simple(case, bucket, live, tiers):
    candidates = [x for x in bucket.order if x in live]
    x = candidates[0]
    if tiers:
        pos = {x: i for i, x in enumerate(bucket.order)}
        stop = min((pos[t.x] for t in bucket.trials if pos[t.x] > pos[x]),
                   default=len(pos))
        candidates = [y for y in candidates if pos[y] < stop]
        x = min(candidates, key=tiers.__getitem__)
    p = bucket.prices[x]
    return Trial(x, case.owner[x], p, None, p, p, p, frozenset(), 1)


def play(case, plan):
    """Evaluate selected bit outcomes and expand trials to physical actions."""
    trace = Trace(plan.mode)
    bits = case.M.bit_length()-1
    tiers = ()
    if plan.mode == 'auto':
        eps = max(case.raw)-1
        if case.K*eps <= 1:
            trace.mode = 'dfs'
        elif case.K*eps**3 <= 1:
            trace.draws.append((bits, plan.mixture))
            trace.mode = 'dfs' if plan.mixture < 8*eps*case.M else 'tiers'
            if trace.mode == 'tiers':
                n = next(n for n in range(1, case.K+1) if n*n >= case.K*eps)
                tiers = tuple(sum(p >= 1 + eps*j/n for j in range(1, n))
                              for p in case.raw)
        else:
            trace.mode = 'main'
    live = set(range(len(case.raw)))
    if trace.mode == 'dfs':
        bands = [(frozenset(live), case.raw)]
    else:
        trace.draws.append((bits, plan.shift))
        bands = case.buckets(plan.shift)
    for members, prices in bands:
        if members.isdisjoint(live):
            continue
        idx = len(trace.buckets)
        mask = plan.reversals[idx] if idx < len(plan.reversals) else 0
        trace.draws.extend((1, mask >> j & 1) for j in range(case.tree.branches))
        bucket = Bucket(case.tree.order(mask), members, prices)
        trace.buckets.append(bucket)
        if trace.mode == 'main':
            pilot = plan.pilot
            trace.draws.extend(categorical(case.K, case.Q, len(prices), pilot))
            if pilot:
                bucket.z = 1 + (grid(case.M, 0)[0]-1) * pilot.location
                bucket.weight = 1 if pilot.ell is None else F(1, 2**(pilot.ell+1))
                bucket.width = F(100*(pilot.i+1)**2 * 2**pilot.j, case.Q)
        while available := members & live:
            t = (choose_main(case, bucket, available) if trace.mode == 'main'
                 else choose_simple(case, bucket, available, tiers))
            bucket.trials.append(t)
            route = case.tree.paths[t.x]
            if t.f is None:
                trace.log.extend((e, True) for e in route)
                trace.cost += case.prices[t.x]
                return trace
            prefix = route[:route.index(t.f)]
            trace.log.extend((e, True) for e in prefix)
            trace.log.append((t.f, False))
            trace.log.extend((e, True) for e in reversed(prefix))
            trace.cost += 2 * sum(case.roads[e][2] for e in prefix)
            removed = case.tree.desc[t.f]
            if trace.mode == 'main':
                y = min(available & removed, key=lambda x: (prices[x], x))
                t.m, t.owner = prices[y], case.owner[y]
                raw = plan.labels.get(t.f, (1 << (bits+96))-1)
                t.label = F(raw+1, 1 << (bits+96))
                trace.draws.append((bits+96, raw))
                trace.notes.append(('failure', t.f, t.q, t.m))
            live.difference_update(removed)
    raise AssertionError('feasible world produced no route')
