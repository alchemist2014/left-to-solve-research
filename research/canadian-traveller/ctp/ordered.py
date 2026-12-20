"""A cap strategy with a stored price for each upstream reservation.

See paper/ordered.tex. The traveller receives a public map, an endpoint
attempt callback, an optional count bound and an integer-bit source.
All costs use units of 1/graph.scale. No hidden state enters planning.
"""
from fractions import Fraction
from math import inf

from . import single
from .bridge import _Arrived, plan
from .chain import ChainTraveller, Domains, Gates
from .graph import Graph, shortest
from .schedule import grid, shift


RATIO = Fraction(4, 3)
P = Fraction(3, 4)
Q = 1 - P
GRID_BITS = 20
ORDER_BITS = 20
ORDER_COUNT = 699051
RULE_BITS = 22
RESTART_COUNT = 1168607
C = Fraction(ORDER_COUNT, 1 << ORDER_BITS)
U = 1 - C
ALPHA = C - U*U/C
LOW = 2*C - 2*Q


def inner_first(bits):
    return bits.getrandbits(ORDER_BITS) < ORDER_COUNT


def continuing_count(gap):
    """Integer size of the preimage of continuing on the 22-bit tape."""
    if not 0 <= gap <= 1-LOW:
        raise AssertionError("attachment price below the guaranteed minimum")
    return (1 << RULE_BITS) * (1-2*gap) // 1


class Reservations(Domains):
    """Nested levels plus one price record or complement marker per push."""
    def __init__(self, cap):
        super().__init__()
        self.cap = cap
        self.records = []

    def resume(self, support, certs):
        domain = super().resume(support, certs)
        height = self.level[next(iter(domain))] if domain else 0
        del self.records[height:]
        return domain

    def reserve(self, j, domain, edge, inner, gap=0):
        v = j.bridges[edge]
        kept = {x for x in domain if j.below(v, x) == inner}
        self.push(kept)
        self.records.append((edge, gap) if inner else None)
        return kept

    def order(self, j, domain, chain, inner, tail, certs):
        """Push the nested layers and freeze each gate price at its birth."""
        best = {}
        if chain and inner:
            for x, (prefix, _, _) in certs.items():
                block = j.block[x]
                best[block] = min(best.get(block, inf), prefix + tail.dist[x])
        for e in reversed(chain) if inner else chain:
            price = best.get(j.block[j.gate(e)], self.cap)
            gap = 1 - price/self.cap
            domain = self.reserve(j, domain, e, inner, gap)

    def gap(self, j, x, h, a, original):
        if j.block[x] == j.block[j.g.edges[h][0]]:
            return 1 - a/self.cap
        # Include original bridges bypassed by the shortened approach.
        passed = set(original[:original.index(h)])
        for record in self.records:
            if record is not None and record[0] in passed:
                return record[1]
        return 0

    def _descent(self, j, common):
        return max(common, key=lambda a: j.tin[j.bridges[a]])

    def _split(self, rng, note):
        return inner_first(rng)

    def select(self, j, certs, tail, rng, note):
        domain = self.resume(j, certs)
        eligible = domain.intersection(certs)
        while eligible:
            root = j.block[min(domain, key=j.tin.get)]
            direct = (x for x in eligible if j.block[x] == root)
            x = min(direct, default=None, key=lambda v: (certs[v][0] + tail.dist[v], v))
            if x is not None:
                return x
            # A subtree's eligible entries form an interval in DFS order.
            # The original policy can skip a run of deterministic descents.
            first = min(eligible, key=j.tin.get)
            last = max(eligible, key=j.tin.get)
            common = [e for e, v in j.bridges.items() if v in domain
                      and j.gate(e) in domain and j.below(v, first) and j.below(v, last)]
            if common:
                e = self._descent(j, common)
                inner = True
                note("only", e)
            else:
                prefix = [0]
                for v in j.tin:
                    prefix.append(prefix[-1] + int(v in eligible))
                e = min(e for e, v in j.bridges.items()
                        if v in domain and j.block[j.gate(e)] == root
                        and prefix[j.tin[v]] < prefix[j.end[v]])
                inner = self._split(rng, note)
                note("split", e, inner)
            domain = self.reserve(j, domain, e, inner)
            eligible.intersection_update(domain)
        raise AssertionError("selected an empty domain")


class OrderedTraveller(ChainTraveller):
    """Reuse the old walk stack, support snapshots and local retry mechanics."""

    def _prefix(self, x, j, h):
        """Retain occurrences of reached endpoints, discarding retraced marks."""
        if not j.prefix_trial(h, x):
            return
        strict = j.block[x] != j.block[self.pos]
        marks = [(self.pos, len(self.steps))]
        residual = U * self.cap
        path = j.detour(self.pos, h)
        trial = 2
        while True:
            depth = len(self.steps)
            self._advance(path, f"prefix-{trial}", self.gates)
            if self._retry() or not strict:
                return
            residual = max(0, residual + self._length(depth) - ALPHA*self.cap)
            self.note("residual", trial, residual)
            if not residual:
                return
            marks.append((self.pos, len(self.steps)))
            labels = shortest(self.g, self.t, self.known, allowed=j.edges,
                              cutoff=(Q*self.cap + residual)//1)
            index = min(range(len(marks)), key=lambda i: labels.dist.get(marks[i][0], inf))
            vertex, depth = marks[index]
            if vertex not in labels.dist:
                self.note("no-mark", trial+1)
                return
            self.note("mark", trial+1, index, len(marks))
            del marks[index+1:]
            self._rewind(depth)
            path = labels.up(vertex)
            trial += 1

    def _take_proposal(self, updated, domain, chain, tail, certs, path, number):
        inner = inner_first(self.rng)
        self.note("chain", number, tuple(chain), inner)
        self.domains.order(updated, domain, chain, inner, tail, certs)
        return inner

    def _decisions(self, j, h, gap):
        count = continuing_count(gap)
        self.note("gap", gap, count)
        continuing = self.rng.getrandbits(RULE_BITS) < count
        number = 0
        while True:
            number += 1
            # The common proposal uses the support BEFORE h failed.
            path = j.detour(self.pos, h)
            _, tail, certs, updated = self._snapshot()
            if continuing:
                domain = self.domains.resume(updated, certs)
                chain = [e for e in path if e in updated.bridges
                         and all(v in domain for v in self.g.edges[e][:2])]
                if not self._take_proposal(updated, domain, chain, tail, certs, path, number):
                    return
            self.gates.extend(updated)
            stage = "chain" if continuing else "force"
            h = self._advance(path, f"{stage}-{number}", self.gates)
            if self._retry() or (not continuing and number == 2):
                return
            # updated is the snapshot taken BEFORE the trial we just walked.
            if h not in updated.edges or h in updated.bridges:
                return
            j = updated

    def _primary_bridge(self, x, j, h, head):
        # The basic rule retraces immediately.
        return

    def _trip(self, x, prefix, suffix, j, head, tail):
        self.gates = Gates(j)
        self.anchor = None
        h = self._advance(prefix, "prefix")
        if h is not None:
            self._prefix(x, j, h)
            return
        self.anchor = len(self.steps)
        h = self._advance(suffix, "primary", self.gates)
        if h in j.bridges:
            self.note("primary-bridge", h)
            return self._primary_bridge(x, j, h, head)
        a = self._length()
        if a <= self.low or any(v in head.dist for v in self.g.edges[h][:2]):
            self._advance(j.detour(self.pos, h), "direct", self.gates)
            self._retry()
        elif not self._retry():
            gap = self.domains.gap(j, x, h, a, tail.up(x))
            self._decisions(j, h, gap)

    def _begin_phase(self, cap):
        self.domains = Reservations(self.cap)
        self.note("phase", cap)

    def phase(self, cap):
        if type(cap) not in (int,Fraction) or cap <= 0:
            raise ValueError("positive rational cap required")
        if self.pos!=self.s or self.steps:
            raise ValueError("phase must start at source")
        if self.s==self.t:
            return True
        self.cap = Fraction(cap)
        self.limit = cap//1
        self.q, self.p, self.low = ((cap*a)//1 for a in (Q, P, LOW))
        self._begin_phase(cap)
        try:
            while True:
                if self.k is not None and len(self.known)==self.k:
                    d = shortest(self.g, self.t, self.known, cutoff=self.limit, stop=self.s)
                    if self.s not in d.dist:
                        break
                    self._advance(d.up(self.s),"complete")
                    raise AssertionError("open route missed target")
                head,tail,certs,j = self._snapshot()
                if not certs:
                    break
                x = self.domains.select(j,certs,tail,self.rng,self.note)
                if x==self.s and not any(e in j.bridges for e in tail.up(x)):
                    prefix, suffix = [], tail.up(x)
                else:
                    prefix, suffix = plan(self.g,x,certs[x],head,tail,j)
                self.note("entry",x)
                self._trip(x,prefix,suffix,j,head,tail)
                self._rewind(0)
                self.note("restart",len(self.known))
        except _Arrived:
            self.note("reached",self.t)
            return True
        self.note("exhausted",self.s)
        return False


def restart_or_single(tr):
    """Use the single-closure theorem on the residual graph with one slot left."""
    while tr.pos != tr.t:
        if tr.k is not None and len(tr.known) == tr.k - 1:
            ids = tuple(e for e in range(len(tr.g.edges)) if e not in tr.known)
            graph = Graph(tr.g.n, [tr.g.edges[e] for e in ids])
            solution = single.build(graph, tr.s, tr.t)
            tr.note("last", ids, solution.bits, solution.counts)

            def mapped(i):
                e = ids[i]
                other = tr.g.other(e, tr.pos)
                if tr.attempt(e):
                    tr.pos = other
                    return True
                tr.known.add(e)
                tr.note("blocked", "last", e, tr.pos)
                return False

            single.navigate(graph, tr.s, tr.t, mapped,
                            bitsource=tr.rng.getrandbits, plan=solution)
            return

        labels = shortest(tr.g, tr.t, tr.known, stop=tr.s)
        if tr.s not in labels.dist:
            raise ValueError("no surviving route")
        try:
            tr._advance(labels.up(tr.s), "shortest")
        except _Arrived:
            return
        tr._rewind(0)
        tr.note("restart", len(tr.known))


def navigate(graph, s, t, attempt, *, k=None, bitsource=None, notes=None):
    """Follow one strategy for the full journey after a single initial choice."""
    tr = OrderedTraveller(graph, s, t, attempt, k=k, bitsource=bitsource, notes=notes)
    if s == t:
        return
    if tr.k == 0 or tr.rng.getrandbits(22) < RESTART_COUNT:
        tr.note("strategy", "restart")
        restart_or_single(tr)
        return
    tr.note("strategy", "ordered")
    first = None
    while True:
        distance = shortest(graph, t, tr.known, stop=s).dist.get(s)
        if distance is None:
            raise ValueError("no surviving route")
        if first is None:
            index = tr.rng.getrandbits(GRID_BITS)
            first = distance * shift(index, GRID_BITS, RATIO)
        cap = grid(first, distance, RATIO)
        if tr.phase(cap):
            return
        first = cap * RATIO
