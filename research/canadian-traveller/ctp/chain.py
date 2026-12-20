"""Randomized online routing with two nested alternative trials.

The unknown blocked set occurs only behind the caller's attempt(edge) callback.
All other state is a function of the public map, the chosen coins and the
failures encountered. Edge lengths and internal thresholds use integer units.
"""
from fractions import Fraction
from math import inf

from .bridge import BridgeTraveller, _Arrived, entries, plan
from .graph import shortest
from .guard import restart
from .schedule import grid, shift
from .support import Support


RATIO = Fraction(1000, 753)


def grid_bits(graph, k):
    """Use the full edge count for precision if k was not supplied."""
    count = len(graph.edges) if k is None else k
    return (16384 * max(1, count) - 1).bit_length()


def inner_first(rng):
    return rng.getrandbits(8) < 177


def use_restart(rng):
    return rng.getrandbits(16) < 14371


class Domains:
    """Encode a nested stack by the deepest live level of each vertex.

    At level i the domain contains exactly the support vertices of level >= i.
    Intersection discards lost vertices. To pop dead domains, truncate all
    depths at the largest depth of a still eligible entry.
    """
    def __init__(self):
        self.level = {}

    def resume(self, support, certs):
        if not certs:
            self.level.clear()
            return set()
        active = max(self.level.get(v, 0) for v in certs)
        self.level = {v: min(active, self.level.get(v, 0)) for v in support.tin}
        return {v for v, d in self.level.items() if d == active}

    def push(self, group):
        for v in group:
            self.level[v] += 1

    def order(self, support, domain, chain, inner):
        """Order the layers of one entire chain, including empty options."""
        if not chain:
            return
        for e in reversed(chain) if inner else chain:
            self.push(v for v in domain
                      if support.below(support.bridges[e], v) == inner)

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
            # If all lie in one child, skip a run of deterministic descents.
            first = min(eligible, key=j.tin.get)
            last = max(eligible, key=j.tin.get)
            common = [e for e, v in j.bridges.items() if v in domain
                      and j.gate(e) in domain and j.below(v, first) and j.below(v, last)]
            if common:
                e = max(common, key=lambda a: j.tin[j.bridges[a]])
                inner = True
                note("only", e)
            else:
                prefix = [0]
                for v in j.tin:
                    prefix.append(prefix[-1] + int(v in eligible))
                e = min(e for e, v in j.bridges.items()
                        if v in domain and j.block[j.gate(e)] == root
                        and prefix[j.tin[v]] < prefix[j.end[v]])
                inner = inner_first(rng)
                note("split", e, inner)
            side = j.bridges[e]
            domain = {v for v in domain if j.below(side, v) == inner}
            self.push(domain)
            eligible.intersection_update(domain)
        raise AssertionError("selected an empty domain")


class Gates:
    """The original gates and any later gates counted on this trip."""
    def __init__(self, support):
        self.bridges = {}
        self.extend(support)

    def extend(self, support):
        for e in support.bridges:
            v = support.gate(e)
            if self.bridges.setdefault(e,v) != v:
                raise AssertionError("old bridge changed direction")

    def gate(self, e):
        return self.bridges[e]


class ChainTraveller(BridgeTraveller):
    def _snapshot(self):
        tail = shortest(self.g, self.t, self.known, cutoff=self.q)
        head = shortest(self.g, self.s, self.known, cutoff=self.p)
        certs = entries(self.g, head, tail, self.known, self.limit)
        if self.s in tail.dist:
            certs[self.s] = (0, None, None)
        j = Support(self.g, tail, self.known, self.q)
        return head, tail, certs, j

    def _length(self, depth=0):
        return sum(self.g.edges[e][2] for e in self.steps[depth:])

    def _retry(self):
        """Exhaust a viable anchor before another decision. Never undo travel
        on a negative viability test. Deeper trials may need the current point.
        """
        tried = False
        while self.anchor is not None:
            y = self.pos
            for e in reversed(self.steps[self.anchor:]):
                y = self.g.other(e, y)
            d = shortest(self.g, self.t, self.known, cutoff=self.q, stop=y)
            if y not in d.dist:
                self.anchor = None
                break
            self._rewind(self.anchor)
            self.note("retry", y)
            self._advance(d.up(y), "local", self.gates)
            tried = True
        return tried

    def _prefix(self, x, j, h):
        """A fixed pre-trip support and up to three extra attempts."""
        if not j.prefix_trial(h,x):
            return
        strict = j.block[x] != j.block[self.pos]
        points = [(self.pos,len(self.steps))]
        self._advance(j.detour(self.pos,h), "prefix-2", self.gates)
        if self._retry() or not strict or self._length(points[0][1]) <= self.late:
            return

        points.append((self.pos,len(self.steps)))
        for trial in (3,4):
            labels = shortest(self.g, self.t, self.known, allowed=j.edges)
            if trial == 3:
                y, depth = (points[0] if labels.dist.get(points[0][0],inf) <= self.first_bound
                            else points[1])
            else:
                y, depth = min(points,key=lambda a: labels.dist.get(a[0],inf))
            if y not in labels.dist:
                if any(v in labels.dist for v,_ in points):
                    raise AssertionError("reachable prefix alternative missed")
                self.note("dead",trial)
                return
            if labels.dist[y] > 2*self.q:
                raise AssertionError("long prefix alternative")
            self._rewind(depth)
            self._advance(labels.up(y), f"prefix-{trial}", self.gates)
            if self._retry() or self._length(depth) <= self.fourth or trial == 4:
                return
            if (y,depth) != points[1]:
                raise AssertionError("earlier point already passed on return")
            points.append((self.pos,len(self.steps)))

    def _decisions(self, j, h):
        """The current failed edge h was a nonbridge of the last support j."""
        for number in (1,2):
            path = j.detour(self.pos,h)
            _, _, certs, updated = self._snapshot()
            domain = self.domains.resume(updated,certs)
            chain = []
            walked = 0
            for e in path:
                u,v,w = self.g.edges[e]
                if walked > self.late:
                    if e not in updated.edges:
                        raise AssertionError("late edge outside updated support")
                    if e in updated.bridges and u in domain and v in domain:
                        chain.append(e)
                walked += w

            inner = inner_first(self.rng)
            self.note("chain",number,tuple(chain),inner)
            self.domains.order(updated,domain,chain,inner)
            if not inner:
                return
            self.gates.extend(updated)
            depth = len(self.steps)
            h = self._advance(path, f"chain-{number}", self.gates)
            if self._retry() or self._length(depth) <= self.late or h in updated.bridges:
                return
            j = updated
        self._advance(j.detour(self.pos,h), "forced", self.gates)
        self._retry()

    def _trip(self,x,prefix,suffix,j):
        self.gates = Gates(j)
        self.anchor = None
        h = self._advance(prefix,"prefix")
        if h is not None:
            self._prefix(x,j,h)
            return
        self.anchor = len(self.steps)
        h = self._advance(suffix,"primary",self.gates)
        if h in j.bridges:
            self.note("primary-bridge",h)
            return
        if self._length() <= self.low:
            self._advance(j.detour(self.pos,h),"forced",self.gates)
            self._retry()
        elif not self._retry():
            self._decisions(j,h)

    def phase(self, cap):
        if type(cap) not in (int,Fraction) or cap <= 0:
            raise ValueError("positive rational cap required")
        if self.pos!=self.s or self.steps:
            raise ValueError("phase must start at source")
        if self.s==self.t:
            return True
        self.limit = cap//1
        self.q, self.p, self.low, self.late, self.first_bound, self.fourth = (
            cap*a//1000 for a in (247,753,892,248,355,448))
        self.domains = Domains()
        self.note("phase",cap)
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
                self._trip(x,prefix,suffix,j)
                self._rewind(0)
                self.note("restart",len(self.known))
        except _Arrived:
            self.note("reached",self.t)
            return True
        self.note("exhausted",self.s)
        return False


def navigate(graph,s,t,attempt,*,k=None,bitsource=None,notes=None):
    """One initial mixture draw, followed by a single policy until arrival."""
    tr = ChainTraveller(graph,s,t,attempt,k=k,bitsource=bitsource,notes=notes)
    if s == t:
        return
    if k == 0 or use_restart(tr.rng):
        tr.note("strategy","restart")
        restart(graph,s,t,attempt,k=tr.k,notes=notes)
        return
    tr.note("strategy","nested")
    bits = grid_bits(graph,tr.k)
    first = None
    while True:
        d = shortest(graph,t,tr.known,stop=s).dist.get(s)
        if d is None:
            raise ValueError("no surviving route")
        if first is None:
            first = d * shift(tr.rng.getrandbits(bits),bits,RATIO)
        cap = grid(first,d,RATIO)
        if tr.phase(cap):
            return
        first = cap*RATIO
