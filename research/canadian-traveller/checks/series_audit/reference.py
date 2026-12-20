"""Offline physical audit for the series-parallel theorem.

Build every potential direct list and its fixed owner before the budget.
This reference has the world and optimal route for checking invariants.
It is deliberately independent of the online implementation.
In coupled runs only, synchronize the timing of independent draws and
skip unused reversals. Checks stay active under optimized Python."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from heapq import heappush, heappop
from math import ceil, inf
from random import Random
import sys

TOTAL = Counter()


class World:
    def __init__(self):
        self.next_v = 0
        self.road = []
        self.hidden = set()
        self.known = set()
        self.opened = set()
        self.tally = 0
        self.log = []
        self.facts = {}

    def vertex(self):
        self.next_v += 1
        return self.next_v

    def length(self, trace):
        return sum(self.road[e][2] for e in trace)

    def distance(self, expr, deletions):
        """Independent flat undirected Dijkstra check of route enumeration."""
        key = expr, frozenset(expr.edges.intersection(deletions))
        if key not in self.facts:
            adj = defaultdict(list)
            for e in expr.edges - deletions:
                a, b, g = self.road[e]
                adj[a].append((b, g))
                adj[b].append((a, g))
            queue = [(0, expr.s)]
            settled = set()
            while queue:
                g, v = heappop(queue)
                if v in settled:
                    continue
                settled.add(v)
                if v == expr.t:
                    self.facts[key] = g
                    break
                for y, h in adj[v]:
                    if y not in settled:
                        heappush(queue, (g + h, y))
            else:
                self.facts[key] = inf
        return self.facts[key]


class Expr:
    def __init__(self, w, a, b, kind, children=(), g=None, failed=False):
        self.w, self.s, self.t, self.kind, self.children = w, a, b, kind, tuple(children)
        self.cache = {}
        self.edges = set()
        if kind == 'E':
            self.edge = len(w.road)
            w.road.append((a, b, g))
            self.edges.add(self.edge)
            if failed:
                w.hidden.add(self.edge)
            return
        for child in children:
            if not (not self.edges & child.edges):
                raise AssertionError('not self.edges & child.edges')
            self.edges.update(child.edges)

    def shortest(self, deleted):
        if self.kind == 'E':
            if self.edge in deleted:
                return inf, ()
            return self.w.road[self.edge][2], (self.edge,)
        key = frozenset(self.edges.intersection(deleted))
        if key not in self.cache:
            values = [child.shortest(key) for child in self.children]
            if self.kind == 'P':
                result = min(values)
            elif any(g == inf for g, _ in values):
                result = inf, ()
            else:
                result = sum(g for g, _ in values), sum((path for _, path in values), ())
            self.cache[key] = result
        return self.cache[key]

    def checked(self, deletions):
        shortest, path = self.shortest(deletions)
        if not (shortest == self.w.distance(self, deletions)):
            raise AssertionError('shortest==self.w.distance(self,deletions)')
        return shortest, path


def expression(w, a, b, spec):
    """Build a binary or n-ary TTSP from nested tuples. Negative edge data means failed."""
    if isinstance(spec, int):
        if not (spec):
            raise AssertionError('spec')
        return Expr(w, a, b, 'E', g=abs(spec), failed=spec < 0)
    kind, *parts = spec
    if not (len(parts) >= 2 and kind in ('P', 'S')):
        raise AssertionError("len(parts)>=2 and kind in ('P','S')")
    if kind == 'P':
        children = [expression(w, a, b, part) for part in parts]
    else:
        sites = [a] + [w.vertex() for _ in parts[1:]] + [b]
        children = [expression(w, x, y, part) for x, y, part in zip(sites, sites[1:], parts)]
    return Expr(w, a, b, kind, children)


class Link:
    def __init__(self, expr, kind, initial, child=None, heavy=None):
        self.expr, self.kind, self.born, self.child, self.heavy = expr, kind, initial, child, heavy
        self.options = child.options if child else (expr.edge,)
        self.true = expr.shortest(expr.w.hidden)
        self.slots = []
        self.macro = None
        self.inner = None
        self.count = 0
        self.rated = 0
        self.used = False
        self.owner = None

    def routes(self):
        if self.child is None:
            return {self.expr.edge: (self,)}
        if self.kind == 'head':
            return {r: (self,) + seq for r, seq in self.child.routes().items()}
        return {r: seq + (self,) for r, seq in self.child.routes().items()}

    def order(self, rng):
        return self.child.order(rng) if self.child else list(self.options)

    def cost(self):
        return self.expr.shortest(self.expr.w.known)[0]


class Fork:
    def __init__(self, branches):
        self.branches = branches
        self.options = tuple(e for t in branches for e in t.options)

    def routes(self):
        return {r: seq for t in self.branches for r, seq in t.routes().items()}

    def order(self, rng):
        if len(self.branches) == 1 and getattr(rng, 'coupled', False):
            return self.branches[0].order(rng)
        branches = self.branches[::-1] if rng.randrange(2) else self.branches
        return sum((t.order(rng) for t in branches), [])


def flatten(expr, known, mode):
    initial, _ = expr.shortest(known)
    if not (initial < inf):
        raise AssertionError('initial<inf')
    if expr.kind == 'E':
        return Link(expr, 'center', initial)
    if expr.kind == 'P':
        return Fork([flatten(t, known, mode) for t in expr.children if t.shortest(known)[0] < inf])
    options = expr.children
    lengths = [t.shortest(known)[0] for t in options]
    p = max(range(len(options)), key=lambda j: lengths[j])
    old = [t.shortest(set())[0] for t in options]
    TOTAL['changed marked child from input'] += p != max(range(len(options)), key=lambda j: old[j])
    heavy = options[p]
    tree = flatten(heavy, known, mode)
    before = [(j, 'head') for j in range(p)]
    after = [(j, 'tail') for j in reversed(range(p + 1, len(options)))]
    arrangement = before + after if mode == 0 else after + before
    for j, kind in reversed(arrangement):
        tree = Link(options[j], kind, lengths[j], tree, heavy)
    return tree


class Context:
    """A structural context rooted at a macro start or a deepest saturated prefix."""

    def __init__(self, run, known, divergence, depth, expr=None, shape=None):
        self.run, self.w = run, run.w
        self.depth = depth
        self.expr = expr
        self.divergence = divergence
        self.critical = divergence is None
        self.inner = expr is None
        self.actual = None
        self.assigned = []
        if expr is not None:
            distance, _ = expr.checked(known)
            self.s, self.t = expr.s, expr.t
            if distance == inf:
                self.shape = None
                return
            shape = flatten(expr, known, run.mode)
        self.shape = shape
        self.routes = shape.routes()
        self.links = set(link for seq in self.routes.values() for link in seq)
        self.edges = set()
        for link in self.links:
            if not (self.edges.isdisjoint(link.expr.edges)):
                raise AssertionError('self.edges.isdisjoint(link.expr.edges)')
            self.edges.update(link.expr.edges)
        self.residual = known & self.edges
        sample = next(iter(self.routes.values()))
        self.s, self.t = sample[0].expr.s, sample[-1].expr.t
        for seq in self.routes.values():
            if not (seq[0].expr.s == self.s and seq[-1].expr.t == self.t):
                raise AssertionError('seq[0].expr.s==self.s and seq[-1].expr.t==self.t')
            if not (all(a.expr.t == b.expr.s for a, b in zip(seq, seq[1:]))):
                raise AssertionError('all(a.expr.t==b.expr.s for a,b in zip(seq,seq[1:]))')
        truth = []
        prefixes = defaultdict(list)
        self.suffix = {}
        for r, seq in self.routes.items():
            g, path = 0, ()
            for j, link in enumerate(seq):
                prefixes[link].append((g, r))
                g += link.true[0]
                path += link.true[1]
                if link.kind != 'head':
                    tail = seq[j:]
                    if not (all(a.kind != 'head' for a in tail)):
                        raise AssertionError("all(a.kind!='head' for a in tail)")
                    if link in self.suffix:
                        if not (self.suffix[link] == tail):
                            raise AssertionError('self.suffix[link]==tail')
                    self.suffix[link] = tail
            truth.append((g, path, r))
        self.D, self.wpath, self.wit = min(truth)
        self.best = {link: min(candidate) for link, candidate in prefixes.items()}
        self.born_tail = {link: sum(a.born for a in seq) for link, seq in self.suffix.items()}
        if expr is not None:
            if not (self.D == expr.checked(self.w.hidden)[0]):
                raise AssertionError('self.D==expr.checked(self.w.hidden)[0]')
            if not (
                min(sum(link.born for link in seq) for seq in self.routes.values()) == distance
            ):
                raise AssertionError(
                    'min(sum(link.born for link in seq) for seq in self.routes.values())==distance'
                )
        if self.critical:
            if not (self.D < inf and set(self.wpath) <= run.optimal):
                raise AssertionError('self.D<inf and set(self.wpath)<=run.optimal')
        self.freeze(shape, known)

    def freeze(self, tree, known):
        if isinstance(tree, Fork):
            for child in tree.branches:
                self.freeze(child, known)
            return
        link = tree
        if link.owner is not None:
            raise AssertionError('link.owner is None')
        link.owner = self
        self.assigned.append(link)
        old = known.intersection(link.expr.edges)
        rated = 0
        while rated < self.run.Q:
            i = len(link.slots)
            g, path = link.expr.shortest(old)
            f = next((e for e in path if e in self.w.hidden), None)
            if f is None:
                break
            old.add(f)
            gap = link.expr.shortest(old)[0] - g
            if not (f not in self.run.slots):
                raise AssertionError('f not in self.run.slots')
            self.run.slots[f] = link, i, g, gap
            link.slots.append((g, gap))
            rated += 4 * g > self.run.m
        else:
            branch = self.divergence
            if branch is None and self.wit not in link.options:
                branch = self, link
            link.macro = Context(self.run, old, branch, self.depth + 1, expr=link.expr)
            if link.kind == 'head':
                link.inner = Context(self.run, known, branch, self.depth + 1, shape=link.child)
                return
        if link.child is not None:
            self.freeze(link.child, known)


class Audit:
    def __init__(self, expr, rng, Q, N, L, mark, mode, budget=None, k=None, alpha=None, bits=None):
        self.expr = expr
        self.w = expr.w
        self.rng, self.Q, self.N, self.L, self.b, self.mode = rng, Q, N, L, F(mark), mode
        self.before = self.w.known.copy()
        self.D, truepath = expr.checked(self.w.hidden)
        self.optimal = set(truepath)
        self.slots = {}
        self.m = expr.checked(self.before)[0]
        self.root = Context(self, self.before, None, 0, expr=expr)
        if not (set(self.slots) <= self.w.hidden - self.before):
            raise AssertionError('set(self.slots)<=self.w.hidden-self.before')
        m = expr.checked(self.w.known)[0]
        if not (0 < m <= self.D < inf):
            raise AssertionError('0<m<=self.D<inf')
        self.k = len(self.w.hidden) if k is None else k
        if not (len(self.w.hidden) <= self.k <= len(self.w.road)):
            raise AssertionError('len(self.w.hidden)<=self.k<=len(self.w.road)')
        self.K = self.k + 1
        self.ell = (2 * self.K - 1).bit_length()
        self.M = M = 1 << (bits if bits is not None else (self.K**4 - 1).bit_length())
        self.alpha = 8 * N * self.ell if alpha is None else alpha
        self.R = 4 * self.alpha + 4
        self.H = 8 * self.ell
        self.breaks = self.overflows = self.stops = self.num_p = self.potential_weight = 0
        self.cheap = self.actual_after = self.surcharge = self.gap_mass = self.critical_count = 0
        if budget is None:
            budget = rng.choice(
                [
                    m,
                    self.D,
                    rng.randint(m, self.D),
                    self.D + rng.randrange(51),
                    F(m * M, rng.randrange(1, M + 1)),
                ]
            )
        self.T = F(budget)
        self.G = self.T * (1 + F(1, N))
        self.cover = self.T >= self.D
        if not (self.T >= m):
            raise AssertionError('self.T>=m')
        self.v = expr.s
        self.stack = []
        self.total = self.local = self.high = self.regular = self.large = self.pass_crossings = 0
        self.initial = self.after = self.paid = self.premium = self.witness = (
            self.witness_large
        ) = 0
        self.V = self.U = self.accum = self.macro = self.inner = self.passes = self.portions = 0
        self.failures = set()
        self.critical_links = set()
        self.exits = Counter()
        self.departures = 0

    def gap_weight(self, gap):
        if gap == inf:
            return self.M
        return min(self.M, ceil(self.M * self.alpha * gap / self.T))

    def flip(self, units, total, label):
        if hasattr(self.rng, 'choose_bit'):
            return self.rng.choose_bit(units, total, label)
        if not (total & (total - 1) == 0):
            raise AssertionError('total&(total-1)==0')
        return self.rng.getrandbits(total.bit_length() - 1) < units

    def travel(self, start):
        return self.w.length(self.stack[start:])

    def rewind(self, base):
        if not (0 <= base <= len(self.stack)):
            raise AssertionError('0<=base<=len(self.stack)')
        while len(self.stack) > base:
            e = self.stack.pop()
            a, b, g = self.w.road[e]
            if not (self.v == b and e in self.w.opened and e not in self.w.hidden):
                raise AssertionError('self.v==b and e in self.w.opened and e not in self.w.hidden')
            self.v = a
            self.w.log.append((e, True))
            self.total += g

    def physical(self, path):
        origin = len(self.stack)
        for e in path:
            a, b, g = self.w.road[e]
            if not (self.v == a and e not in self.w.known):
                raise AssertionError('self.v==a and e not in self.w.known')
            self.w.log.append((e, e not in self.w.hidden))
            if e in self.w.hidden:
                self.w.known.add(e)
                self.local += 2 * self.travel(origin)
                self.rewind(origin)
                if not (e not in self.failures):
                    raise AssertionError('e not in self.failures')
                self.failures.add(e)
                return e
            self.stack.append(e)
            self.w.opened.add(e)
            self.v = b
            self.total += g
        return None

    def laminar(self):
        selected = self.critical_links
        sets = {a: frozenset(a.true[1]) for a in selected}
        true = {a: a.true[0] for a in selected}
        f = {a: a.born + sum(gap for g, gap in a.slots[: a.count]) for a in selected}
        children = defaultdict(list)
        for a in selected:
            if not (a.kind != 'center' and a.heavy is not None):
                raise AssertionError("a.kind!='center' and a.heavy is not None")
            if not (0 < a.born <= f[a] <= true[a]):
                raise AssertionError('0<a.born<=f[a]<=true[a]')
            if not (sets[a] <= self.optimal):
                raise AssertionError('sets[a]<=self.optimal')
            if not (a.born <= a.heavy.shortest(self.w.hidden)[0]):
                raise AssertionError('a.born<=a.heavy.shortest(self.w.hidden)[0]')
            parents = []
            for b in selected - {a}:
                if sets[a] < sets[b]:
                    parents.append(b)
                else:
                    if not (not sets[a] & sets[b] or sets[b] < sets[a]):
                        raise AssertionError('not sets[a]&sets[b] or sets[b]<sets[a]')
            parent = min(parents, key=lambda x: true[x]) if parents else None
            children[parent].append(a)
            limit = true[parent] if parent else self.D
            if not (a.born <= limit - true[a]):
                raise AssertionError('a.born<=limit-true[a]')
        bound = (len(selected) + 1).bit_length()
        counts = Counter()

        def visit(p):
            d = true[p] if p else self.D
            fnow = f[p] if p else self.expr.shortest(self.before)[0]
            branches = children[p]
            if not (fnow <= d - sum(true[x] - x.born for x in branches)):
                raise AssertionError('fnow<=d-sum(true[x]-x.born for x in branches)')
            for x in branches:
                visit(x)
            counts[p] = int(p is not None) + sum(counts[x] for x in branches)
            if len(branches) > 1:
                largest = max(branches, key=counts.get)
                for a in branches:
                    if a != largest:
                        if not (counts[a] * 2 <= counts[p]):
                            raise AssertionError('counts[a]*2<=counts[p]')

        visit(None)
        if not (counts[None] == len(selected)):
            raise AssertionError('counts[None]==len(selected)')
        if not (sum(f[a] - a.born for a in selected) <= self.D):
            raise AssertionError('sum(f[a]-a.born for a in selected)<=self.D')
        if not (sum(a.born for a in selected) <= (2 * bound + 1) * self.D):
            raise AssertionError('sum(a.born for a in selected)<=(2*bound+1)*self.D')
        large = {a for a in selected if 4 * f[a] > self.D}
        minima = [a for a in large if not any(sets[b] < sets[a] for b in large)]
        if not (len(minima) <= 3):
            raise AssertionError('len(minima)<=3')
        if not (sum(f[a] for a in large) <= 4 * self.D):
            raise AssertionError('sum(f[a] for a in large)<=4*self.D')
        if not (self.witness <= 4 * self.Q * self.D):
            raise AssertionError('self.witness<=4*self.Q*self.D')
        if not (
            self.gap_mass * self.T <= self.alpha * self.D * self.M + len(self.failures) * self.T
        ):
            raise AssertionError(
                'self.gap_mass*self.T<=self.alpha*self.D*self.M+len(self.failures)*self.T'
            )
        activ = {a for a in selected if a.rated == self.Q}
        if not (all(4 * f[a] > self.m for a in activ)):
            raise AssertionError('all(4*f[a]>self.m for a in activ)')
        if not (len(activ) * self.m <= 32 * self.D):
            raise AssertionError('len(activ)*self.m<=32*self.D')
        if not (self.critical_count <= 1 + 2 * len(activ)):
            raise AssertionError('self.critical_count<=1+2*len(activ)')
        if not (self.critical_count * self.m <= self.m + 64 * self.D):
            raise AssertionError('self.critical_count*self.m<=self.m+64*self.D')
        for a in selected:
            local = sum(4 * g > self.D for g, delta in a.slots[: a.count])
            if not (local <= self.Q):
                raise AssertionError('local<=self.Q')
        TOTAL['max sum b / D percent'] = max(
            TOTAL['max sum b / D percent'], 100 * sum(a.born for a in selected) // self.D
        )
        TOTAL['max critical link family'] = max(TOTAL['max critical link family'], len(selected))

    def finish(self):
        ok = Search(self, self.root).run()
        n = len(self.failures)
        if not (self.failures == self.w.known - self.before and self.failures <= self.w.hidden):
            raise AssertionError(
                'self.failures==self.w.known-self.before and self.failures<=self.w.hidden'
            )
        if not (ok or (not self.cover and n > 0)):
            raise AssertionError('ok or (not self.cover and n>0)')
        if not (self.V * self.Q <= n):
            raise AssertionError('self.V*self.Q<=n')
        if not (self.macro <= 1 + self.V and self.inner <= self.V):
            raise AssertionError('self.macro<=1+self.V and self.inner<=self.V')
        if not (self.passes <= self.portions <= self.V):
            raise AssertionError('self.passes<=self.portions<=self.V')
        if not (self.departures <= n + 3 * self.V + 1):
            raise AssertionError('self.departures<=n+3*self.V+1')
        if not (self.num_p <= n * self.M):
            raise AssertionError('self.num_p<=n*self.M')
        if not (self.overflows <= n):
            raise AssertionError('self.overflows<=n')
        self.laminar()
        self.w.tally += len(self.slots) if self.cover else self.paid
        if not (self.w.tally <= len(self.w.hidden)):
            raise AssertionError('self.w.tally<=len(self.w.hidden)')
        if not (self.high <= (3 * self.alpha * self.N + 1) * self.V * self.T):
            raise AssertionError('self.high<=(3*self.alpha*self.N+1)*self.V*self.T')
        if not (self.regular <= 2 * self.G * (4 * self.V + int(ok) + self.overflows + self.U)):
            raise AssertionError('self.regular<=2*self.G*(4*self.V+int(ok)+self.overflows+self.U)')
        if not (self.pass_crossings <= 4 * self.T * self.V):
            raise AssertionError('self.pass_crossings<=4*self.T*self.V')
        if not (self.total <= self.local + self.regular + self.large + self.pass_crossings):
            raise AssertionError(
                'self.total<=self.local+self.regular+self.large+self.pass_crossings'
            )
        if not (self.actual_after <= self.after * (self.D + self.T / self.N)):
            raise AssertionError('self.actual_after<=self.after*(self.D+self.T/self.N)')
        upper = self.initial + 2 * (
            self.actual_after + self.high + self.premium + self.witness + self.surcharge
        )
        if not (self.local + self.large <= upper):
            raise AssertionError('self.local+self.large<=upper')
        TOTAL.update(
            sweeps=1,
            macro=self.macro,
            inner=self.inner,
            charged_failures=n,
            activated=self.V,
            marks=self.U,
            actual_distance=self.total,
            below_coverage=int(ok and not self.cover),
            paid_cheap=self.cheap,
            overflows=self.overflows,
            stop_bits=self.stops,
            critical_searches=self.critical_count,
            passes=self.passes,
            portions=self.portions,
        )
        TOTAL.update(self.exits)
        return ok


class Search:
    def __init__(self, audit, context):
        self.a, self.c = audit, context
        self.w, self.q, self.N, self.L = audit.w, audit.Q, audit.N, audit.L
        self.T, self.G = audit.T, audit.G
        self.critical = context.critical
        self.covered = self.critical and audit.cover
        audit.critical_count += int(self.critical)
        self.entry = len(audit.stack)
        if not (audit.v == context.s and context.actual is None):
            raise AssertionError('audit.v==context.s and context.actual is None')
        context.actual = self
        if context.inner:
            audit.inner += 1
        else:
            audit.macro += 1
        TOTAL['max actual nesting'] = max(TOTAL['max actual nesting'], context.depth)
        self.right = []
        self.cuts = set()
        self.events = []
        if context.shape is None:
            return
        if not (self.w.known.intersection(context.edges) == context.residual):
            raise AssertionError('self.w.known.intersection(context.edges)==context.residual')
        self.order = context.shape.order(audit.rng)
        self.pos = {r: i for i, r in enumerate(self.order)}
        self.bounds = {}
        for link in context.links:
            coords = sorted(self.pos[r] for r in link.options)
            if not (coords == list(range(coords[0], coords[-1] + 1))):
                raise AssertionError('coords==list(range(coords[0],coords[-1]+1))')
            self.bounds[link] = coords[0], coords[-1]
            if not (link.count == link.rated == 0 and not link.used):
                raise AssertionError('link.count==link.rated==0 and not link.used')

    def side(self, link):
        lo, hi = self.bounds[link]
        w = self.pos[self.c.wit]
        return -1 if hi < w else (1 if lo > w else 0)

    def prices(self):
        lens = {link: link.cost() for link in self.c.links}
        prices = {r: sum(lens[a] for a in seq) for r, seq in self.c.routes.items()}
        if not self.c.inner:
            if not (min(prices.values()) == self.c.expr.checked(self.w.known)[0]):
                raise AssertionError('min(prices.values())==self.c.expr.checked(self.w.known)[0]')
        if self.covered:
            if not (prices[self.c.wit] <= self.T):
                raise AssertionError('prices[self.c.wit]<=self.T')
        return lens, prices

    def choose(self):
        self.lens, self.prices_at = self.prices()
        eligible = [r for r in self.order if self.prices_at[r] <= self.T]
        if not eligible:
            return False
        start = self.pos[eligible[0]]
        self.end = min((i for i in self.cuts if i > start), default=len(self.order))

        def tier(r):
            return ceil(self.prices_at[r] * self.L / self.T)

        self.r = min((r for r in eligible if self.pos[r] < self.end), key=tier)
        self.tier = tier(self.r)
        self.route = self.c.routes[self.r]
        self.accepted = 0
        self.crossed = []
        self.since = 0
        return True

    def run(self):
        if self.c.shape is None:
            if not (not self.c.inner and self.c.expr.shortest(self.w.known)[0] == inf):
                raise AssertionError(
                    'not self.c.inner and self.c.expr.shortest(self.w.known)[0]==inf'
                )
            return False
        while self.choose():
            n = len(self.a.failures)
            self.a.departures += 1
            if self.depart():
                self.check_ranks()
                if not (self.a.v == self.c.t):
                    raise AssertionError('self.a.v==self.c.t')
                return True
            if not (len(self.a.failures) > n):
                raise AssertionError('len(self.a.failures)>n')
            if not (self.a.v == self.c.s and len(self.a.stack) == self.entry):
                raise AssertionError('self.a.v==self.c.s and len(self.a.stack)==self.entry')
        self.check_ranks()
        if not (not self.covered):
            raise AssertionError('not self.covered')
        return False

    def invoke(self, link):
        if not (not link.used and link.rated == self.q):
            raise AssertionError('not link.used and link.rated==self.q')
        link.used = True
        if link.owner is not self.c:
            raise AssertionError('link.owner is self.c')
        if self.covered:
            if not (self.side(link) != 1):
                raise AssertionError('self.side(link)!=1')
        if not self.crossed:
            self.a.passes += 1
            x = self.a.travel(self.entry)
            if not (x <= self.G):
                raise AssertionError('x<=self.G')
            self.a.regular += 2 * x
        self.crossed.append(link)
        self.a.portions += 1
        if (getattr(self.a.rng, 'coupled', False) and link.cost() > self.T) or not Search(
            self.a, link.macro
        ).run():
            self.a.exits['busy child exhausted'] += 1
            return False
        if link.kind == 'head':
            if not (len(self.crossed) == 1):
                raise AssertionError('len(self.crossed)==1')
            if not (link.inner is not None and self.a.v == link.inner.s):
                raise AssertionError('link.inner is not None and self.a.v==link.inner.s')
            if not Search(self.a, link.inner).run():
                self.a.exits['inner exhaustion'] += 1
                return False
            self.a.exits['inner success'] += 1
        if self.since:
            self.a.exits['positive reset'] += 1
        self.since = 0
        return True

    def return_pass(self):
        if not (self.crossed):
            raise AssertionError('self.crossed')
        costs = self.prices()[1]
        for active in self.crossed:
            if not (all(costs[r] > self.T for r in active.options)):
                raise AssertionError('all(costs[r]>self.T for r in active.options)')
        self.a.rewind(self.entry)
        self.a.exits['pass returns'] += 1
        return False

    def classify(self, link, g, gap, regular, x):
        r, y = self.c.best[link]
        high = gap * self.a.alpha * self.N > g
        if regular:
            if not (x + g <= self.G and r <= x):
                raise AssertionError('x+g<=self.G and r<=x')
            if not (link.kind != 'head' or x == r):
                raise AssertionError("link.kind!='head' or x==r")
        if not regular and high:
            self.a.high += g
            return 'high pass'
        amount = g + r if high else g
        if not (amount <= self.G):
            raise AssertionError('amount<=self.G')
        if self.covered:
            side = self.side(link)
            if side == 0:
                if 4 * g <= self.a.D:
                    self.a.cheap += 1
                    self.a.initial += 2 * g
                    return 'cheap witness'
                if not (4 * g > self.a.m):
                    raise AssertionError('4*g>self.a.m')
                self.a.witness += g
                return 'witness'
            if side == 1:
                if not (regular and self.pos[self.r] > self.pos[self.c.wit]):
                    raise AssertionError('regular and self.pos[self.r]>self.pos[self.c.wit]')
                if not (self.prices_at[self.r] < self.prices_at[self.c.wit] <= self.c.D):
                    raise AssertionError(
                        'self.prices_at[self.r]<self.prices_at[self.c.wit]<=self.c.D'
                    )
                if not (x + g <= self.a.D + self.T / self.N):
                    raise AssertionError('x+g<=self.a.D+self.T/self.N')
                self.a.actual_after += x + g
                self.a.after += 1
                return 'after'
        if self.a.cover:
            if self.c.divergence is None:
                if not (self.side(link) == -1):
                    raise AssertionError('self.side(link)==-1')
            else:
                context, first = self.c.divergence
                if not (context.critical and context.actual.side(first) == -1):
                    raise AssertionError('context.critical and context.actual.side(first)==-1')
                self.a.exits['inherited comparison'] += 1
        self.a.initial += 2 * amount
        self.a.paid += 1
        return 'included'

    def possible_premium(self, link, x, weight):
        r, y = self.c.best[link]
        if link.kind == 'head':
            if not (x == r):
                raise AssertionError('x==r')
            return F(0)
        prefix = self.route[: self.route.index(link)]
        u = sum(self.lens[p] for p in prefix)
        if not (x <= u + self.T / self.N):
            raise AssertionError('x<=u+self.T/self.N')
        allowance = self.T / self.N + self.T / self.L
        if u - r <= self.T / self.L:
            return allowance
        old = self.c.born_tail[link]
        current = sum(self.lens[p] for p in self.c.suffix[link])
        start, end = r + old, u + old - self.T / self.L
        if not (0 <= start < end <= self.T):
            raise AssertionError('0<=start<end<=self.T')
        if not (self.prices_at[y] <= r + current):
            raise AssertionError('self.prices_at[y]<=r+current')
        if not (self.prices_at[y] + self.T / self.L < self.prices_at[self.r]):
            raise AssertionError('self.prices_at[y]+self.T/self.L<self.prices_at[self.r]')
        if not (self.pos[self.r] < self.end <= self.pos[y]):
            raise AssertionError('self.pos[self.r]<self.end<=self.pos[y]')
        if self.order[self.end] not in link.options:
            raise AssertionError('self.order[self.end] in link.options')
        self.events.append((self.end, link, start, end, weight))
        self.a.potential_weight += weight
        self.a.exits['potential premiums'] += 1
        self.a.exits['nonsaturated premium probabilities'] += weight < self.a.M
        self.a.exits['premium inside inner'] += self.c.inner
        for above in self.c.suffix[link][1:]:
            if above.owner is not self.c:
                raise AssertionError('above.owner is self.c')
            r2, y2 = self.c.best[above]
            if r2 + self.c.born_tail[above] < end and y2 not in link.options:
                if not (self.prices_at[y2] + self.T / self.L < self.prices_at[self.r]):
                    raise AssertionError('self.prices_at[y2]+self.T/self.L<self.prices_at[self.r]')
                if not (self.pos[y2] > self.bounds[link][1]):
                    raise AssertionError('self.pos[y2]>self.bounds[link][1]')
                self.a.exits['far representative checks'] += 1
        return allowance + end - start

    def check_ranks(self):
        M = self.a.M
        cap = self.a.R * M
        if not self.events:
            return
        mass = {
            L: sum(self.a.gap_weight(d) for g, d in L.slots if g <= self.G)
            for L in self.c.assigned
            if L.kind != 'head'
        }
        if not (all(x <= cap for x in mass.values())):
            raise AssertionError('all(x<=cap for x in mass.values())')
        # All membership conditions use closed lower bounds and open uppers.
        # The active contributors and eligible ancestors are constant on
        # each cell between these breakpoints, including its left endpoint.
        points = {x for row in self.events for x in row[2:4]}
        lo_z, hi_z = min(points), max(points)
        for link, value in mass.items():
            threshold = self.c.best[link][0] + self.c.born_tail[link]
            if value and lo_z <= threshold < hi_z:
                points.add(threshold)
        for z in sorted(points):
            block = defaultdict(list)
            for mark, link, start, end, weight in self.events:
                if start <= z < end:
                    block[mark].append((link, weight))
            groups = Counter()
            for mark, items in block.items():
                A = max(items, key=lambda p: len(self.c.suffix[p[0]]))[0]
                if not (all(x in self.c.suffix[A] for x, _ in items)):
                    raise AssertionError('all(x in self.c.suffix[A] for x,_ in items)')
                groups[A] += sum(w for _, w in items)
            for A, num in groups.items():
                chain = []
                weight = 0
                for B in reversed(self.c.suffix[A][1:]):
                    r, y = self.c.best[B]
                    if r + self.c.born_tail[B] <= z and mass[B]:
                        chain.append((B, weight, weight + mass[B]))
                        weight += mass[B]
                if not (num <= weight + cap):
                    raise AssertionError('num<=weight+cap')
                cut = 0
                planned = []
                for B, lo, hi in chain:
                    if cut >= lo and cut < hi and weight - cut >= 4 * cap:
                        if not (weight - hi > cap):
                            raise AssertionError('weight-hi>cap')
                        y = self.c.best[B][1]
                        if not (y not in A.options):
                            raise AssertionError('y not in A.options')
                        if not (self.pos[y] > self.bounds[A][1]):
                            raise AssertionError('self.pos[y]>self.bounds[A][1]')
                        for old, prior in planned:
                            if not (lo - prior > cap):
                                raise AssertionError('lo-prior>cap')
                            if not (old not in B.options):
                                raise AssertionError('old not in B.options')
                        planned.append((y, hi))
                        cut += 6 * cap
                        self.a.exits['weighted separated comparisons'] += 1
                if not (weight <= 6 * cap * len(planned) + 4 * cap):
                    raise AssertionError('weight<=6*cap*len(planned)+4*cap')
                TOTAL['max simultaneous potential weight rounded up'] = max(
                    TOTAL['max simultaneous potential weight rounded up'], (num + M - 1) // M
                )

    def failure(self, link, e, g, x):
        gap = link.cost() - g
        if not (self.a.slots[e] == (link, link.count, g, gap)):
            raise AssertionError('self.a.slots[e]==(link,link.count,g,gap)')
        if link.owner is not self.c:
            raise AssertionError('link.owner is self.c')
        link.count += 1
        link.rated += 4 * g > self.a.m
        self.a.exits['ignored below quota price'] += 4 * g <= self.a.m
        if not (link.rated <= self.q):
            raise AssertionError('link.rated<=self.q')
        if self.critical and self.side(link) == 0:
            self.a.critical_links.add(link)
        regular = not self.crossed
        category = self.classify(link, g, gap, regular, x)
        self.a.exits[category] += 1
        if link.rated == self.q:
            self.a.V += 1
            self.a.exits['delayed activation'] += link.count > self.q
        if not regular:
            if not (link.kind != 'head'):
                raise AssertionError("link.kind!='head'")
            if link.rated == self.q:
                self.a.exits['in-pass activation'] += 1
            return False
        high = gap * self.a.alpha * self.N > g
        p = self.a.gap_weight(gap)
        if not (0 <= p <= self.a.M):
            raise AssertionError('0<=p<=self.a.M')
        if not high:
            if not (p * self.T * self.N <= self.a.M * g + self.N * self.T):
                raise AssertionError('p*self.T*self.N<=self.a.M*g+self.N*self.T')
        possible = self.possible_premium(link, x, p) if high else 0
        self.a.num_p += p
        if self.covered and self.side(link) == 0:
            self.a.gap_mass += p
        if getattr(self.a.rng, 'coupled', False):
            mark = self.a.flip(self.a.b.numerator, self.a.b.denominator, 'mark')
            stop = self.a.flip(p, self.a.M, 'gap')
        else:
            stop = self.a.flip(p, self.a.M, 'gap')
            mark = self.a.flip(self.a.b.numerator, self.a.b.denominator, 'mark')
        self.a.stops += stop
        self.a.exits['fractional gap draws'] += 0 < p < self.a.M
        if link.rated == self.q:
            left = self.bounds[link][0]
            self.cuts.add(left)
            self.a.exits['activation before chosen'] += left < self.pos[self.r]
        if mark:
            self.a.U += 1
            self.cuts.add(self.pos[self.r])
            if self.covered and self.pos[self.r] > self.pos[self.c.wit]:
                if self.right:
                    i, t = self.right[-1]
                    if not (self.pos[self.r] < i and self.tier > t):
                        raise AssertionError('self.pos[self.r]<i and self.tier>t')
                self.right.append((self.pos[self.r], self.tier))
                if not (len(self.right) <= self.L):
                    raise AssertionError('len(self.right)<=self.L')
        if mark or link.rated == self.q:
            self.a.regular += 2 * x
        elif stop:
            self.a.large += 2 * x
            self.a.exits['nonhigh stops'] += not high
            if category == 'after':
                pass
            elif category in ('cheap witness', 'witness') or not high:
                self.a.surcharge += x
            else:
                if not (x - self.c.best[link][0] <= possible):
                    raise AssertionError('x-self.c.best[link][0]<=possible')
                self.a.premium += possible
        elif self.N * (self.accepted + gap) > self.T:
            self.a.overflows += 1
            self.a.regular += 2 * x
            if not (gap < self.T / self.a.alpha):
                raise AssertionError('gap<self.T/self.a.alpha')
        else:
            if not (gap < self.T / self.a.alpha):
                raise AssertionError('gap<self.T/self.a.alpha')
            self.accepted += gap
            return False
        self.a.rewind(self.entry)
        return True

    def depart(self):
        seq = list(self.route)
        while seq:
            link = seq[0]
            if not (link.owner is self.c and link.expr.s == self.a.v):
                raise AssertionError('link.owner is self.c and link.expr.s==self.a.v')
            if link.rated == self.q:
                if not self.invoke(link):
                    return self.return_pass()
                seq = seq[1:]
                if link.kind == 'head':
                    skip = link.inner.links
                    seq = [t for t in seq if t not in skip]
                    if not (all(a.kind == 'tail' for a in seq)):
                        raise AssertionError("all(a.kind=='tail' for a in seq)")
                continue
            g, path = link.expr.shortest(self.w.known)
            x = self.a.travel(self.entry)
            if not self.crossed:
                if not (x + g <= self.G):
                    raise AssertionError('x+g<=self.G')
            elif g > self.T:
                self.a.exits['pass cost exhaustion'] += 1
                return self.return_pass()
            e = self.a.physical(path)
            if e is not None:
                if self.failure(link, e, g, x):
                    return False
                continue
            if not (self.a.v == link.expr.t and link.true[0] == g):
                raise AssertionError('self.a.v==link.expr.t and link.true[0]==g')
            if not (len(link.slots) == link.count):
                raise AssertionError('len(link.slots)==link.count')
            seq.pop(0)
            if self.crossed:
                self.a.pass_crossings += 2 * g
                self.since += g
                if not (self.since <= 2 * self.T):
                    raise AssertionError('self.since<=2*self.T')
                if self.since > self.T and seq:
                    self.a.exits['retirements'] += 1
                    return self.return_pass()
        if not self.crossed:
            x = self.a.travel(self.entry)
            if not (x <= self.G):
                raise AssertionError('x<=self.G')
            self.a.regular += 2 * x
        return True


def sample(rng, depth):
    if depth == 0 or (depth <= 3 and rng.random() < 0.24):
        g = rng.choice([1, 2, 7, 18, 65, rng.randint(1, 130)])
        return -g if rng.random() < 0.52 else g
    kind = rng.choice(['P', 'P', 'S'])
    arity = rng.choice([2, 2, 2, 3, 4])
    return (
        kind,
        *(
            sample(rng, depth - 1 if j == 0 else rng.randint(max(0, depth - 3), depth - 1))
            for j in range(arity)
        ),
    )


def random_test(index):
    rng = Random(20264711 + index)
    w = World()
    a, b = w.vertex(), w.vertex()
    spec = sample(rng, rng.randint(2, 7))
    n = expression(w, a, b, spec)
    if n.shortest(w.hidden)[0] == inf:
        n = Expr(w, a, b, 'P', [n, expression(w, a, b, rng.randint(70, 420))])
    for _ in range(len(w.hidden) + 1):
        Q = rng.choice([1, 1, 2, 2, 3, 5])
        run = Audit(
            n,
            rng,
            Q,
            rng.choice([2, 3, 4, 8]),
            rng.choice([1, 2, 4, 10, 40, 100]),
            rng.choice([0, 0.125, 0.375, 0.625, 1]),
            rng.randrange(2),
        )
        if run.finish():
            return
    raise AssertionError('nontermination')


if __name__ == '__main__':
    size = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    first = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    for i in range(first, first + size):
        try:
            random_test(i)
        except Exception:
            print('failed index', i, 'seed', 20264711 + i, flush=True)
            raise
    print(
        'TTSP-v3 seed start',
        20264711 + first,
        'worlds',
        size,
        dict(sorted(TOTAL.items())),
        flush=True,
    )
