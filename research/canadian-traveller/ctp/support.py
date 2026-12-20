"""Terminal support and bridge reservations. Parallel edges keep distinct IDs."""
from collections import defaultdict

from .graph import shortest


def choose_index(rng, size):
    """One bounded draw. No option has more than twice another's mass."""
    if size < 1:
        raise ValueError("empty option set")
    return 0 if size == 1 else rng.getrandbits((size - 1).bit_length()) % size


class Support:
    """A snapshot of J. Only build from target labels truncated at q."""

    def __init__(self, graph, labels, known, q):
        self.g = graph
        self.t = labels.root
        self.q = q
        self.edges = {e for u, d in labels.dist.items() for _, w, e in graph.adj[u]
                      if d + w <= q and e not in known}
        self.bridges = {}  # edge ID -> upstream endpoint
        self.tin, self.end = {}, {}
        self.block = {}   # vertex -> top vertex of its current block
        self._decompose()

    def _decompose(self):
        """Iterative low-link DFS. A bridge side is a half-open DFS interval."""
        t = self.t
        self.tin[t] = 0
        low = {t: 0}
        parent = {}
        stack = [(t, iter(self.g.adj[t]))]
        while stack:
            u, row = stack[-1]
            for v, _, e in row:
                if e not in self.edges or (u != t and parent[u][1] == e):
                    continue
                if v in self.tin:
                    low[u] = min(low[u], self.tin[v])
                    continue
                parent[v] = (u, e)
                self.tin[v] = low[v] = len(self.tin)
                stack.append((v, iter(self.g.adj[v])))
                break
            else:
                self.end[u] = len(self.tin)
                stack.pop()
                if u != t:
                    p, edge = parent[u]
                    if low[u] > self.tin[p]:
                        self.bridges[edge] = u
                    low[p] = min(low[p], low[u])
        self.block[t] = t
        for v, (u, e) in parent.items():
            self.block[v] = v if e in self.bridges else self.block[u]

    def below(self, u, v):
        """Whether v lies in the DFS subtree at u."""
        return self.tin[u] <= self.tin[v] < self.end[u]

    def internal(self, bridge, edge):
        """Both endpoints of edge belong to the upstream side of bridge."""
        u, v, _ = self.g.edges[edge]
        root = self.bridges[bridge]
        return self.below(root, u) and self.below(root, v)

    def gate(self, bridge):
        return self.g.other(bridge, self.bridges[bridge])

    def prefix_trial(self, e, x):
        """Exclude nonbridges separated from the chosen entry by any bridge."""
        if e not in self.edges or e in self.bridges:
            return False
        return self.below(self.block[self.g.edges[e][0]], x)

    def detour(self, y, failed):
        """Return a shortest detour in the original J minus the nonbridge."""
        if failed not in self.edges or failed in self.bridges:
            raise ValueError("detour requires a nonbridge of the old support")
        labels = shortest(self.g, self.t, {failed}, cutoff=2*self.q,
                          stop=y, allowed=self.edges)
        return labels.up(y)

    def path_options(self, entries, stack, rng, notes=None):
        """Retain old choices by physical ID. Do not reserve new ancestors."""
        # Validity of a child side is tested by a sum over a DFS interval.
        options = defaultdict(list)
        prefix = [0]
        for v in self.tin:
            prefix.append(prefix[-1] + int(v in entries))
        for v in sorted(entries):
            options[self.block[v]].append(("direct", v))
        live = set()
        for e in sorted(self.bridges):
            v = self.bridges[e]
            if prefix[self.end[v]] != prefix[self.tin[v]]:
                options[self.block[self.gate(e)]].append(("side", e))
                live.add(e)
        root = self.t
        while stack:
            kind, value = stack[-1]
            if kind == "direct" and value in entries:
                return value
            if kind == "side" and value in live:
                root = self.bridges[value]
                break
            stack.pop()
        while True:
            choices = options[root]
            idx = choose_index(rng, len(choices))
            chosen = choices[idx]
            if notes is not None:
                notes.append(("reserve", root, tuple(choices), idx))
            stack.append(chosen)
            kind, value = chosen
            if kind == "direct":
                return value
            root = self.bridges[value]
