"""A frozen shortest path tree and its regions after known tree failures."""
from math import inf


class Tree:
    def __init__(self, labels, radius):
        self.root = labels.root
        self.parent = {}
        self.depth = {self.root: 0}
        children = {}
        for v, d in labels.dist.items():
            if v != self.root and d <= radius:
                u, e = labels.parent[v]
                self.parent[v] = u, e
                self.depth[v] = self.depth[u] + 1
                children.setdefault(u, []).append(v)
        self.pre = []
        stack = [self.root]
        while stack:
            v = stack.pop()
            self.pre.append(v)
            stack.extend(sorted(children.get(v, ()), reverse=True))

    def roots(self, known):
        """Map each vertex to its highest vertex reachable using uncut tree edges."""
        roots = {self.root: self.root}
        for v in self.pre[1:]:
            u, e = self.parent[v]
            roots[v] = v if e in known else roots[u]
        return roots

    def path(self, x, y):
        up, down = [], []
        while x != y:
            if self.depth[x] >= self.depth[y]:
                x, e = self.parent[x]
                up.append(e)
            else:
                y, e = self.parent[y]
                down.append(e)
        up.extend(reversed(down))
        return up

    def minimum(self, root, roots, dist):
        # Minimize over all vertices, regardless of prefix eligibility.
        return min((v for v in self.pre if roots[v] == root),
                   key=lambda v: (dist.get(v, inf), v))

    def choose(self, candidates, order, known, dist):
        if order in ("left", "right"):
            it = self.pre if order == "left" else reversed(self.pre)
            return next(v for v in it if v in candidates)
        if order != "exit":
            raise ValueError("unknown phase order")
        roots = self.roots(known)
        root = min((roots[v] for v in candidates), key=lambda r: (-self.depth[r], r))
        w = self.minimum(root, roots, dist)
        # A root-to-w ancestor's score is its own depth. All other vertices
        # inherit the score of their parent. Scores equal depth(LCA(v,w)).
        score = {w: self.depth[w]}
        while w != self.root:
            w = self.parent[w][0]
            score[w] = self.depth[w]
        for v in self.pre:
            if v not in score:
                score[v] = score[self.parent[v][0]]
        return min((v for v in candidates if roots[v] == root),
                   key=lambda v: (-score[v], v))
