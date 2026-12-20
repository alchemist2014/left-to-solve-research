"""Small-instance graph oracle, independent of the route and order helpers."""

from collections import defaultdict


class Geometry:
    """Use physical edge erasure, full descendant sets and Bellman relaxation."""

    def __init__(self, graph, source, target, closed_at_source):
        self.edges = graph.edges
        self.target = target
        self.adj = [[] for _ in range(graph.n)]
        inner = set()
        for edge, (u, v, _) in enumerate(self.edges):
            if u == v:
                continue
            self.adj[u].append((edge, v))
            self.adj[v].append((edge, u))
            if source not in (u, v):
                inner.add(edge)
        self.vertices = self.component(target, inner)
        self.inner = {e for e in inner if self.edges[e][0] in self.vertices}
        self.sites = {
            e: v
            for e, v in self.adj[source]
            if e not in closed_at_source and v in self.vertices
        }
        self.bits = 1
        while 2**self.bits < len(self.inner) + 1:
            self.bits += 1
        distance, parent = self.labels(set())
        self.tree = {e for _, e in parent.values()}
        self.price = {e: self.edges[e][2] + distance[v] for e, v in self.sites.items()}
        self._prepare_order()

    def component(self, vertex, allowed):
        seen = {vertex}
        work = [vertex]
        for u in work:
            for edge, v in self.adj[u]:
                if edge in allowed and v not in seen:
                    seen.add(v)
                    work.append(v)
        return seen

    def bridge(self, edge, known):
        u, v, _ = self.edges[edge]
        return v not in self.component(u, self.inner - known - {edge})

    def labels(self, known):
        available = self.inner - known
        distance = {self.target: 0}
        for _ in range(len(self.vertices) - 1):
            old = distance.copy()
            for edge in available:
                u, v, w = self.edges[edge]
                for x, y in ((u, v), (v, u)):
                    if x in old and (y not in distance or distance[y] > old[x] + w):
                        distance[y] = old[x] + w
            if old == distance:
                break

        # Among all possible final edges choose the predecessor which would
        # have settled earliest, then the smallest parallel physical ID.
        parent = {}
        for u in distance:
            if u == self.target:
                continue
            _, v, edge = min(
                (distance[v], v, edge)
                for edge, v in self.adj[u]
                if edge in available
                and v in distance
                and distance[u] == distance[v] + self.edges[edge][2]
            )
            parent[u] = (v, edge)
        return distance, parent

    def _prepare_order(self):
        bridges = {e for e in self.inner if self.bridge(e, set())}
        depth, below, tree = {}, {}, set()
        children = defaultdict(list)

        def visit(u, level):
            depth[u] = level
            below[u] = {u}
            for e, v in self.adj[u]:
                if e in self.inner and v not in depth:
                    tree.add(e)
                    children[u].append((e, v))
                    visit(v, level + 1)
                    below[u].update(below[v])

        visit(self.target, 0)
        low = {}
        self.block = {}
        for u in depth:
            endpoints = [
                depth[x]
                for e in self.inner - tree
                if set(self.edges[e][:2]) & below[u]
                for x in self.edges[e][:2]
            ]
            low[u] = min([depth[u]] + endpoints)
            if u not in self.block:
                for v in self.component(u, self.inner - bridges):
                    self.block[v] = u
        self.roots = [u for u in depth if self.block[u] == u]
        self.rows = {}
        for u in depth:
            attached = [(e, None) for e, v in self.sites.items() if v == u]
            row = sorted(children[u] + attached)
            if children[u]:
                last = min(children[u], key=lambda pair: (low[pair[1]], pair[0]))
                row.remove(last)
                row.append(last)
            self.rows[u] = row

    def order(self, bits):
        flip = {u: bits(1) for u in self.roots}

        def walk(u):
            row = self.rows[u]
            for edge, v in row[::-1] if flip[self.block[u]] else row:
                if v is None:
                    yield edge
                else:
                    yield from walk(v)

        result = tuple(walk(self.target))
        if sorted(result) != sorted(self.sites):
            raise ValueError("reference order lost or duplicated an arm")
        return result

    def active(self, now, known, cap, component_rule):
        if component_rule:
            return {
                edge
                for edge, v in self.sites.items()
                if v in now
                and self.price[edge] <= cap
                and any(now[u] <= cap for u in self.component(v, self.tree - known))
            }
        return {
            edge
            for edge, v in self.sites.items()
            if v in now and self.edges[edge][2] + now[v] <= cap
        }

    def route(self, arm, parent):
        v = self.sites[arm]
        path = [arm]
        while v != self.target:
            v, edge = parent[v]
            path.append(edge)
        return path

    def trip(self, arm, parent, blocked, actions):
        path = self.route(arm, parent)
        for i, edge in enumerate(path):
            actions.append((edge, edge not in blocked))
            if edge in blocked:
                actions.extend((back, True) for back in reversed(path[:i]))
                return edge, sum(self.edges[e][2] for e in path[:i])
        return None
