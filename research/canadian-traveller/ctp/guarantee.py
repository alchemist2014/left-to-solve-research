"""Exact worst continuation cost after committing to a move.

Every physical closure pattern compatible with observed statuses and a
surviving s-to-t route is allowed. Queries are perfect and have no travel
cost. All lengths, including spent and additive limits, use Graph's internal
integer units. Divide by graph.scale to convert a distance back to the input
units. Ratios are dimensionless.
"""
from fractions import Fraction
from heapq import heappop, heappush
from math import inf
from typing import NamedTuple


class Certificate(NamedTuple):
    """A maximizing optimistic path. Keep this path and all verified links.

    In arrival-only mode the value is 0 or infinity. The path is empty on
    guaranteed arrival and otherwise witnesses a stranding completion.
    """
    value: int | Fraction | float
    path: tuple[int, ...]


def _search(net, source, target=None, *, allowed=None, closed=(), deleted=()):
    """Directed Dijkstra with an optional stopping vertex."""
    if source in deleted or target in deleted:
        return {}, {}
    tentative = {source: 0}
    settled, parent = {}, {}
    queue = [(0,source)]
    while queue:
        d,u = heappop(queue)
        if u in settled:
            continue
        settled[u] = d
        if u == target:
            break
        for v,w,e in net.out[u]:
            if (e in closed or v in deleted or
                    (allowed is not None and e not in allowed)):
                continue
            if d+w < tentative.get(v,inf):
                tentative[v] = d+w
                parent[v] = (u,e)
                heappush(queue,(d+w,v))
    return settled, parent


def _backward(s,t,parent):
    path = []
    while t != s:
        t,e = parent[t]
        path.append(e)
    return tuple(reversed(path))


def _latest(net,s,t,closed,deadline):
    """Largest feasible departure time from s with upper arrival deadlines.

    A missing deadline is +infinity. Avoid adding large integers to floats.
    Each successor points to a vertex already finalized, even in a tie.
    """
    label = {t: deadline.get(t,inf)}
    queue = [(-label[t],t)]
    final, successor = set(), {}
    while queue:
        neg,y = heappop(queue)
        if y in final:
            continue
        final.add(y)
        if y == s:
            path, x = [], s
            while x != t:
                x,e = successor[x]
                path.append(e)
            return Certificate(-neg,tuple(path))
        for x,w,e in net.incoming[y]:
            if x in final or e in closed:
                continue
            via = inf if neg == -inf else -neg-w
            new = min(deadline.get(x,inf),via)
            if new > label.get(x,-inf):
                label[x] = new
                successor[x] = y,e
                heappush(queue,(-new,x))
    raise ValueError("no feasible completion")


def _ratio(net,s,t,closed,deadline):
    """Remove one bottleneck of each shortest surviving candidate path."""
    deleted, best = set(), None
    while True:
        dist,parent = _search(net,s,t,closed=closed,deleted=deleted)
        if t not in dist:
            if best is None:
                raise ValueError("no feasible completion")
            return best
        x, slack, cut = t, inf, None
        while True:
            if x in deadline and deadline[x]-dist[x] < slack:
                slack, cut = deadline[x]-dist[x], x
            if x == s:
                break
            x = parent[x][0]
        if cut is None:
            return Certificate(inf,_backward(s,t,parent))
        score = 1 + Fraction(slack,dist[t])
        if best is None or score > best.value:
            best = Certificate(score,_backward(s,t,parent))
        # Every remaining path through cut has a weakly longer prefix and
        # total length. Negative slacks can never beat the first candidate.
        # The verified distances in deadline must stay fixed.
        deleted.add(cut)


def _reach(net,s,t,edges,exclude):
    """Find any path using a specified set of links, or any except that set."""
    stack = [s]
    visited, parent = {s}, {}
    while stack:
        u = stack.pop()
        if u == t:
            break
        for v,_,e in net.out[u]:
            if v not in visited and (e in edges) != exclude:
                visited.add(v)
                parent[v] = u,e
                stack.append(v)
    return visited, parent


def _arrival(net,s,t,v,opened,closed):
    reached,_ = _reach(net,v,None,opened,False)
    if t in reached or s in reached:
        return Certificate(0,())
    stack, parent, seen = [s], {}, {s}
    while stack:
        u = stack.pop()
        if u == t:
            return Certificate(inf,_backward(s,t,parent))
        for x,_,e in net.out[u]:
            if e not in closed and x not in reached and x not in seen:
                parent[x] = u,e
                seen.add(x)
                stack.append(x)
    return Certificate(0,())


def _links(graph, ids):
    result = set()
    for e in ids:
        graph.validate_edge(e)
        result.add(e)
    return result


def evaluate(net,s,t,v,spent,opened,closed,*,objective="excess"):
    """Return the exact worst excess, ratio, or possibility of stranding.

    The spent integer includes the route to v. It may include an additional
    sunk cost. The observed-open graph must allow s to reach v within spent.
    For the three objectives use 'excess', 'ratio' or 'arrival'. The latter
    tests universal viability, without any travel ceiling.
    """
    g = net.graph
    for vertex in (s,t,v):
        g.validate_vertex(vertex)
    if s == t or type(spent) is not int or spent < 0:
        raise ValueError("expected distinct terminals and nonnegative integer spent")
    opened,closed = _links(g,opened),_links(g,closed)
    if opened & closed:
        raise ValueError("conflicting disclosures")
    if _search(net,s,v,allowed=opened)[0].get(v,inf) > spent:
        raise ValueError("prefix is not verified within spent")
    if objective == "arrival":
        if t not in _reach(net,s,t,closed,True)[0]:
            raise ValueError("no feasible completion")
        return _arrival(net,s,t,v,opened,closed)
    distances,_ = _search(net,v,allowed=opened)
    deadline = {x:spent+r for x,r in distances.items()}
    if objective == "excess":
        return _latest(net,s,t,closed,deadline)
    if objective == "ratio":
        return _ratio(net,s,t,closed,deadline)
    raise ValueError("unknown objective")


def _limit(objective,limit):
    if objective == "arrival" and limit is None:
        return 0
    if (objective not in ("ratio","excess") or type(limit) not in (int,Fraction)
            or limit < (1 if objective=="ratio" else 0)):
        raise ValueError("invalid objective or guarantee limit")
    return limit


def _observe(g,u,local,opened,closed):
    incident = {e for _,_,e in g.adj[u]}
    failed = _links(g,local())
    if not failed <= incident or failed & opened or (incident-failed) & closed:
        raise ValueError("inconsistent local disclosure")
    closed.update(failed)
    opened.update(incident-failed)


def _query(e,check,opened,closed):
    ok = check(e)
    if type(ok) is not bool:
        raise ValueError("remote status must be a boolean")
    (opened if ok else closed).add(e)
    return ok


def travel(net,s,t,local,step,check,*,objective="arrival",limit=None):
    """A reference online strategy using the exact test at each proposed move.

    Query the nearest unknown link of the current shortest continuation if
    the requested guarantee would otherwise fail. Stops querying as soon as
    the move is certified. Returns the actual length in internal units.
    """
    g = net.graph
    g.validate_vertex(s)
    g.validate_vertex(t)
    bound = _limit(objective,limit)
    opened,closed = set(),set()
    u,spent = s,0
    while u != t:
        _observe(g,u,local,opened,closed)
        dist,parent = _search(net,u,t,closed=closed)
        if t not in dist:
            raise ValueError("no feasible continuation")
        route = _backward(u,t,parent)
        e = route[0]
        v,cost = g.other(e,u),spent+g.edges[e][2]
        for a in route:
            if a in opened:
                continue
            cert = evaluate(net,s,t,v,cost,opened,closed,objective=objective)
            if cert.value <= bound:
                break
            if not _query(a,check,opened,closed):
                break
        # A failed probe invalidates this route. A fully verified shortest
        # continuation attains the previous state's optimum in every world.
        if not closed.isdisjoint(route):
            continue
        step(e)
        u,spent = v,cost
    return spent
