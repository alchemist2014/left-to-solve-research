"""One-failure query optimum in directed and mixed graphs.

For the minimum query count and guaranteed arrival in the one-failure model,
use travel(net, s, t, trip.local, trip.step, trip.check, k=1, penalty=None).
Without trip.check a local-only policy can get stranded even for k=1.
For k>1 all options are heuristics with possible stranding.
Positive integer distances and penalties below use the Graph's internal units.
"""
from heapq import heappop, heappush


class Network:
    """Each physical link has one hidden status and two permission flags."""

    def __init__(self, graph, flags):
        if len(flags) != len(graph.edges):
            raise ValueError("expected two flags for each physical link")
        self.graph = graph
        self.out, self.incoming = [[] for _ in range(graph.n)], [[] for _ in range(graph.n)]
        self.reversible = bytearray(len(flags))
        self.priority = 1
        for e, ((u, v, w), pair) in enumerate(zip(graph.edges, flags)):
            if len(pair) != 2 or any(x not in (0,1) for x in pair):
                raise ValueError("directions must be two bits")
            self.reversible[e] = bool(pair[0] and pair[1] and u != v)
            self.priority += w
            if pair[0] and u != v:
                self.out[u].append((v,w,e))
                self.incoming[v].append((u,w,e))
            if pair[1] and u != v:
                self.out[v].append((u,w,e))
                self.incoming[u].append((v,w,e))

    def penalty(self, value):
        # None means first minimize query count, then distance. Any simple
        # path's length is strictly smaller than this big integer.
        if value is None:
            return self.priority
        if type(value) is not int or value < 0:
            raise ValueError("expected a nonnegative penalty or None")
        return value


def dominators(net, target, known):
    """Immediate dominators toward target. Unreachable vertices have parent -1.

    Lengauer and Tarjan (1979), simple link and path compression, on the
    reversed flow graph. Arrays are indexed by original vertex, except dfs.
    """
    n = net.graph.n
    father = [-1]*n
    rank = [-1]*n
    dfs = [target]
    rank[target] = 0
    stack = [(target, iter(net.incoming[target]))]
    while stack:
        v, adj = stack[-1]
        for w, _, e in adj:
            if rank[w] < 0 and e not in known:
                father[w] = v
                rank[w] = len(dfs)
                dfs.append(w)
                stack.append((w, iter(net.incoming[w])))
                break
        else:
            stack.pop()

    ancestor = [-1]*n
    label = list(range(n))
    semi = rank.copy()
    bucket = {}
    parent = [-1]*n
    parent[target] = target

    def best(v):
        chain = []
        u = v
        while ancestor[u] >= 0 and ancestor[ancestor[u]] >= 0:
            chain.append(u)
            u = ancestor[u]
        for u in reversed(chain):
            a = ancestor[u]
            if semi[label[a]] < semi[label[u]]:
                label[u] = label[a]
            ancestor[u] = ancestor[a]
        return label[v]

    for w in reversed(dfs[1:]):
        for v, _, e in net.out[w]:
            if rank[v] >= 0 and e not in known:
                semi[w] = min(semi[w], semi[best(v)])
        bucket.setdefault(dfs[semi[w]], []).append(w)
        p = father[w]
        ancestor[w] = p
        for v in bucket.pop(p, ()):
            u = best(v)
            parent[v] = u if semi[u] < semi[v] else p
    for w in dfs[1:]:
        if parent[w] != dfs[semi[w]]:
            parent[w] = parent[parent[w]]
    return parent, dfs


def intervals(n, target, parent, dfs):
    children = {}
    for x in dfs[1:]:
        children.setdefault(parent[x], []).append(x)
    order, end = [-1]*n, [-1]*n
    i, stack = 0, [target]
    while stack:
        x = stack.pop()
        if x < 0:
            end[~x] = i
        else:
            order[x] = i
            i += 1
            stack.append(~x)
            stack.extend(children.get(x, ()))
    return order, end


class Forecast:
    """Routes and mandatory links for a public graph minus observed failures."""

    def __init__(self, net, target, known):
        net.graph.validate_vertex(target)
        known = tuple(known)
        for e in known:
            net.graph.validate_edge(e)
        self.net, self.t, self.known = net, target, frozenset(known)
        parent, dfs = dominators(net, target, self.known)
        self.parent = parent
        n = net.graph.n
        tin, end = intervals(n, target, parent, dfs)
        self.tin, self.end = tin, end
        self.critical = [None]*n
        self.count = [0]*n
        for u in dfs[1:]:
            only = None
            for v, _, e in net.out[u]:
                if tin[v] < 0 or tin[u] <= tin[v] < end[u] or e in self.known:
                    continue
                if only is not None:
                    only = None
                    break
                only = e
            self.critical[u] = only
            # Each strict dominator precedes u in DFS order.
            self.count[u] = self.count[parent[u]] + (only is not None)
        self.trees = {}

    def reachable(self, u):
        self.net.graph.validate_vertex(u)
        return self.tin[u] >= 0

    def mandatory(self, u):
        """In order of occurrence along any simple continuation."""
        if not self.reachable(u):
            raise ValueError("unreachable")
        while u != self.t:
            if self.critical[u] is not None:
                yield self.critical[u]
            u = self.parent[u]

    def introduced(self, u, v):
        """A first failure on any such link would strand us after u→v."""
        if not (self.reachable(u) and self.reachable(v)):
            raise ValueError("unreachable")
        while not self.tin[v] <= self.tin[u] < self.end[v]:
            if self.critical[v] is not None:
                yield self.critical[v]
            v = self.parent[v]

    def tree(self, penalty):
        """Reverse shortest tree, adding a penalty per critical step."""
        extra = self.net.penalty(penalty)
        if extra not in self.trees:
            self.trees[extra] = self.weighted_tree(lambda edge, weight: extra)
        return self.trees[extra]

    def weighted_tree(self, surcharge, factor=1):
        """Multiply lengths by factor and add a nonnegative critical-step fee."""
        if type(factor) is not int or factor < 1:
            raise ValueError("expected a positive integer scale")
        n = self.net.graph.n
        dist, pred = [None]*n, [None]*n
        dist[self.t] = 0
        q = [(0,self.t)]
        while q:
            d, y = heappop(q)
            if dist[y] != d:
                continue
            for x, w, e in self.net.incoming[y]:
                if e in self.known:
                    continue
                extra = surcharge(e, w) if self.critical[x] == e else 0
                if extra < 0:
                    raise ValueError("negative surcharge")
                nd = d + factor*w + extra
                if dist[x] is None or dist[x] > nd:
                    dist[x], pred[x] = nd, e
                    heappush(q, (nd,x))
        return pred


def travel(net, s, t, local, step, check=None, *, penalty=0, k=1,
           forecasts=None, exposure=None):
    """Execute online, returning whether t was reached.

    local() discloses the blocked incident links at the current vertex.
    step(e) executes an observed-open move. Optional check(e) returns True
    for an open link. forecasts(known), if provided, only memoizes Forecast.
    exposure=(a,b) selects a length surcharge a/b on critical steps instead
    of an additive penalty. It is used only before exhausting the budget.
    """
    g = net.graph
    g.validate_vertex(s)
    g.validate_vertex(t)
    net.penalty(penalty)
    if exposure is not None:
        from .risk import exposure_tree, validate_exposure
        validate_exposure(*exposure)
        if penalty != 0:
            raise ValueError("choose a single route objective")
    if type(k) is not int or k < 0:
        raise ValueError("invalid failure bound")
    pos, seen, failed, info = s, set(), set(), None
    while pos != t:
        incident = {e for _,_,e in g.adj[pos]}
        blocked = set(local())
        if (not blocked <= incident or blocked & seen != incident & failed):
            raise ValueError("inconsistent disclosure")
        seen.update(incident)
        failed.update(blocked)
        if len(failed) > k:
            raise ValueError("too many failures")
        if info is None or len(info.known) != len(failed):
            info = (Forecast(net,t,failed) if forecasts is None
                    else forecasts(frozenset(failed)))
            if info.known != failed or info.t != t or info.net is not net:
                raise ValueError("inconsistent forecast")
            if not info.reachable(pos):
                return False
            if len(failed) < k and exposure is not None:
                pred = exposure_tree(info,*exposure)
            else:
                pred = info.tree(0 if len(failed) == k else penalty)
        e = pred[pos]
        v = g.other(e, pos)
        if check is not None and len(failed) < k:
            for a in info.introduced(pos, v):
                if a not in seen:
                    seen.add(a)
                    if not check(a):
                        failed.add(a)
                        break
            if len(failed) > len(info.known):
                continue
        step(e)
        pos = v
    return True


def route_budget(net, s, t, budget, *, forecast=None):
    """Shortest clear route that guarantees arrival within budget for k=1.

    Return a list of physical link IDs, or None if no such policy exists.
    """
    g = net.graph
    g.validate_vertex(s)
    g.validate_vertex(t)
    if type(budget) is not int or budget < 0:
        raise ValueError("invalid query budget")
    info = Forecast(net,t,()) if forecast is None else forecast
    if info.known or info.t != t or info.net is not net:
        raise ValueError("expected a clear forecast")
    if not info.reachable(s):
        return None
    limit = min(g.n-1, budget)
    start = (s,0)
    dist, pred, heap = {start:0}, {}, [(0,start)]
    while heap:
        d, state = heappop(heap)
        if d != dist[state]:
            continue
        u, count = state
        if u == t:
            path = []
            while state != start:
                state, e = pred[state]
                path.append(e)
            return path[::-1]
        for v, w, e in net.out[u]:
            if not info.reachable(v):
                continue
            num = count + (info.critical[u] == e) + info.count[v] - info.count[u]
            if num > limit:
                continue
            nxt, nd = (v,num), d+w
            if nxt not in dist or dist[nxt] > nd:
                dist[nxt] = nd
                pred[nxt] = state, e
                heappush(heap,(nd,nxt))
    return None
