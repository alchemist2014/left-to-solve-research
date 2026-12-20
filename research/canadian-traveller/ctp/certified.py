"""Scalable sufficient tests for directed travel with accurate individual checks.

No upper bound on the number of static physical failures is used. A surviving
s-to-t route is promised. The local comparison arm alone can get stranded.
See experiments/GUARANTEES.md for reproducing each rule.
"""
from heapq import heappop, heappush
from math import inf

from .guarantee import _backward, _observe, _query
from .mandatory import dominators


MODES = ("whole","optimal","quarter","double","safe","cautious","local")
PRICES = ("plain","previous","flat100","flat500","scale3","scale8","scale16")
_SCALE = {"scale3":3,"scale8":8,"scale16":16}
_FLAT = {"flat100":10000,"flat500":50000}


class Plan:
    """Cacheable map information depending only on target and known failures."""
    def __init__(self,net,t,closed):
        net.graph.validate_vertex(t)
        self.net, self.t, self.closed = net, t, frozenset(closed)
        for e in self.closed:
            net.graph.validate_edge(e)
        self.parent,_ = dominators(net,t,self.closed)
        self.trees = {}

    def shortest(self,cautious):
        return self.scored("previous" if cautious else "plain")

    def scored(self,pricing):
        """Minimize a planning score. These distances do not measure travel."""
        if pricing not in PRICES:
            raise ValueError("invalid pricing")
        return self._tree(pricing,_SCALE.get(pricing,1),_FLAT.get(pricing,0))

    def multiplied(self,scale):
        """Planning tree with positive integral multiplier on one-way steps."""
        if type(scale) is not int or scale < 1:
            raise ValueError("positive integral scale required")
        pricing = "plain" if scale==1 else "scale"+str(scale)
        return self._tree(pricing,scale,0)

    def _tree(self,pricing,scale,fee):
        if pricing in self.trees:
            return self.trees[pricing]
        n = self.net.graph.n
        dist, pred = [inf]*n, [None]*n
        dist[self.t] = 0
        queue = [(0,self.t)]
        while queue:
            d,y = heappop(queue)
            if d != dist[y]:
                continue
            for x,w,e in self.net.incoming[y]:
                if e in self.closed:
                    continue
                cost = d+w
                if not self.net.reversible[e]:
                    cost = d+w*scale+fee
                    if pricing=="previous" and y != self.parent[x]:
                        cost += 100000
                if cost < dist[x]:
                    pred[x],dist[x] = e,cost
                    heappush(queue,(cost,x))
        self.trees[pricing] = pred,dist
        return pred,dist


def _witness(net,v,targets,opened,closed,limit):
    """Find a route from v, minimizing unknown links then length up to a cap."""
    best, parent, heap = {v:(0,0)}, {}, [(0,0,v)]
    while heap and limit:
        queries,d,x = heappop(heap)
        if best[x] != (queries,d):
            continue
        limit -= 1
        if x in targets:
            return list(_backward(v,x,parent))
        for y,w,e in net.out[x]:
            if e in closed:
                continue
            candidate = queries+(e not in opened),d+w
            if y not in best or candidate < best[y]:
                best[y] = candidate
                parent[y] = x,e
                heappush(heap,(*candidate,y))
    return None


def _segment(g,pred,start,stops):
    x, route = start, []
    while x not in stops:
        e = pred[x]
        x = g.other(e,x)
        route.append(e)
    return route


def _mark(plan,marked,opened,touched):
    """Close the viable vertices under postdominators and verified predecessors.

    The caller lists both endpoints of each new observation in touched. After
    a new failure the caller lists every marked vertex, since the immediate
    dominators may change in the new optimistic graph.
    """
    todo = list(marked.intersection(touched))
    while todo:
        u = todo.pop()
        p = plan.parent[u]
        if p < 0:
            raise ValueError("no feasible completion for marked vertex")
        if p not in marked:
            marked.add(p)
            todo.append(p)
        for v,_,e in plan.net.incoming[u]:
            if e in opened and v not in marked:
                marked.add(v)
                todo.append(v)


def _return(plan,u,v,e,opened,remaining,limit):
    g = plan.net.graph
    w = g.edges[e][2]
    if remaining <= w:
        return None,0
    if 2*w <= remaining and plan.net.reversible[e]:
        return [e],2*w
    route = _witness(plan.net,v,{u},opened,plan.closed,limit)
    if route is not None:
        debit = w+sum(g.edges[a][2] for a in route)
        if debit <= remaining:
            return route,debit
    return None,0


def travel(net,s,t,local,step,check,*,mode="safe",plans=None,search_limit=128,pricing=None):
    """Return length in graph units, or None on local-only stranding.

    With mode="safe", pricing can select an alternative positive score
    for the planning tree. It does not change witness costs or marks.
    The optional plans(frozenset(closed)) callback can memoize Plan objects.
    All status information comes only from local() and check(physical_id).
    """
    g = net.graph
    g.validate_vertex(s)
    g.validate_vertex(t)
    if mode not in MODES or type(search_limit) is not int or search_limit < 0:
        raise ValueError("invalid mode or search limit")
    if pricing is not None and (mode!="safe" or pricing not in PRICES):
        raise ValueError("pricing requires safe mode and a known score")
    mark_mode = mode in ("safe","cautious")
    opened,closed = set(),set()
    marked,touched = {s,t},set()
    pos,spent = s,0
    plan,remaining = None,None
    while pos != t:
        _observe(g,pos,local,opened,closed)
        if plan is None or len(closed)!=len(plan.closed):
            plan = Plan(net,t,closed) if plans is None else plans(frozenset(closed))
            if plan.net is not net or plan.closed!=closed or plan.t!=t:
                raise ValueError("incorrect plan")
            if plan.parent[pos]<0:
                if mode=="local":
                    return None
                raise ValueError("no feasible continuation")
            if pricing is None:
                pred,dist = plan.shortest(mode in ("cautious","local"))
            else:
                pred,dist = plan.scored(pricing)
            if remaining is None:
                initial = dist[s]
                remaining = initial if mode=="double" else initial//4 if mode=="quarter" else 0
            if mark_mode:
                touched.update(marked)
        e = pred[pos]
        v = g.other(e,pos)
        moves, verify, debit = [e],[],0
        if mark_mode:
            touched.add(pos)
            touched.update(x for x,_,_ in g.adj[pos])
            _mark(plan,marked,opened,touched)
            touched.clear()
            if v not in marked:
                verify = _witness(net,v,marked,opened,closed,search_limit)
                if verify is None:
                    verify = _segment(g,pred,v,marked)
        elif mode=="whole":
            moves = verify = _segment(g,pred,pos,{t})
        elif mode!="local" and plan.parent[pos]!=v:
            verify,debit = _return(plan,pos,v,e,opened,remaining,search_limit)
            if verify is None:
                moves = verify = _segment(g,pred,pos,{plan.parent[pos]})

        # Never spend the allowance on an unsuccessful query. The suffix of
        # a rejected witness need not be checked.
        for a in verify:
            if a in opened:
                continue
            if mark_mode:
                touched.update(g.edges[a][:2])
            if not _query(a,check,opened,closed):
                break
        if len(closed)!=len(plan.closed):
            continue
        remaining -= debit
        for i,a in enumerate(moves):
            if i:
                _observe(g,pos,local,opened,closed)
            if a not in opened:
                raise AssertionError("unverified movement")
            step(a)
            pos = g.other(a,pos)
            spent += g.edges[a][2]
    return spent
