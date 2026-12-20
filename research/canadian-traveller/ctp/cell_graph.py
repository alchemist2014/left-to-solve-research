"""Two fixed trees and fresh optimistic distances for graph-cell navigation.

No true component, hidden cell or unseen failure is an input to this module.
The depth-first tree determines order. The shortest-path tree determines
availability. Only the current shortest paths determine movement.
"""

from .graph import shortest


def _depth_first(graph, s, t):
    """Only the target component after removing s. Skip all loops."""
    edges = set()
    depth = {t: 0}
    low = {t: 0}
    parents = {}
    stack = [(t, iter(graph.adj[t]))]
    while stack:
        u, row = stack[-1]
        for v, _, edge in row:
            if v == s or v == u or (u != t and edge == parents[u][1]):
                continue
            edges.add(edge)
            if v in depth:
                low[u] = min(low[u], depth[v])
                continue
            parents[v] = (u, edge)
            depth[v] = low[v] = depth[u] + 1
            stack.append((v, iter(graph.adj[v])))
            break
        else:
            stack.pop()
            if u != t:
                v, _ = parents[u]
                low[v] = min(low[v], low[u])
    return edges, depth, low, parents


class RoadOrder:
    """Ordering and fixed original prices, keyed by physical source edge."""

    def __init__(self, graph, s, t, source_closed):
        self.graph, self.t = graph, t
        self.edges, depth, low, parents = _depth_first(graph, s, t)
        self.bits = max(1, len(self.edges).bit_length())
        self.tree = shortest(graph, t, (), allowed=self.edges)
        self.site, self.price = {}, {}
        self.block = {t: t}
        self.roots = [t]
        self.rows = {v: [] for v in depth}
        for v, (u, edge) in parents.items():
            self.rows[u].append((edge, v))
            if low[v] > depth[u]:
                self.roots.append(v)
                self.block[v] = v
            else:
                self.block[v] = self.block[u]
        for v, weight, edge in graph.adj[s]:
            if v in depth and edge not in source_closed:
                self.site[edge] = v
                self.price[edge] = weight + self.tree.dist[v]
                self.rows[v].append((edge, None))
        if not self.site:
            raise ValueError("no route from an open source edge")

        # Moving the low child to an end keeps every unbranched core
        # difference of two subtrees consecutive, even under block reversal.
        for row in self.rows.values():
            row.sort()
            children = [
                (low[v], edge, i) for i, (edge, v) in enumerate(row) if v is not None
            ]
            if children:
                row.append(row.pop(min(children)[2]))

    def order(self, rng):
        flips = {v for v in self.roots if rng.getrandbits(1)}
        order = []
        stack = [(None, self.t)]
        while stack:
            edge, v = stack.pop()
            if v is None:
                order.append(edge)
                continue
            row = self.rows[v]
            stack.extend(row if self.block[v] in flips else reversed(row))
        return tuple(order)

    def refresh(self, known):
        return shortest(self.graph, self.t, known, allowed=self.edges)

    def nominal(self, arm, now):
        return self.graph.edges[arm][2] + now.dist[self.site[arm]]

    def triggers(self, now, known, mode):
        """Least budget for each connected arm to be available right now."""
        if mode == "history":
            return {
                edge: self.nominal(edge, now)
                for edge, v in self.site.items()
                if v in now.dist
            }
        # Original labels enumerate each parent before its children.
        group = {self.t: self.t}
        best = {}
        for v in self.tree.dist:
            if v != self.t:
                u, edge = self.tree.parent[v]
                group[v] = v if edge in known else group[u]
            if v in now.dist:
                root = group[v]
                d = now.dist[v]
                best[root] = min(best.get(root, d), d)
        return {
            edge: max(self.price[edge], best[group[v]])
            for edge, v in self.site.items()
            if v in now.dist
        }

    def run_minimum(self, order, x, old, new, cap):
        """New losses in the maximal *currently* unreachable run at x.

        A previously disconnected position lies in the run but contributes
        no price. Never filter the run by price, availability or attempt.
        """
        left, right = x, x + 1
        while left and self.site[order[left - 1]] not in new.dist:
            left -= 1
        while right < len(order) and self.site[order[right]] not in new.dist:
            right += 1
        return min(
            self.price[arm]
            for arm in order[left:right]
            if self.site[arm] in old.dist and self.price[arm] <= cap
        )

    def try_arm(self, arm, now, attempt):
        """Finish, or return to s and report the first failed link."""
        forward = [arm] + now.up(self.site[arm])
        cost = 0
        for index, edge in enumerate(forward):
            if not attempt(edge):
                if index == 0:
                    raise ValueError("incomplete source closure observations")
                for back in reversed(forward[:index]):
                    if not attempt(back):
                        raise ValueError("traversed edge changed state")
                return edge, cost
            cost += self.graph.edges[edge][2]
        return None
