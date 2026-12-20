"""Contract the frozen physical road graph using only the supplied sites.

Raw vertex and segment IDs are zero-based. Macro vertices follow ascending
raw vertex ID. Store chains from the smaller endpoint to the larger one and
order them by (smaller endpoint, larger endpoint, first raw segment ID).
An ordering is independent of the permissions for either traversal.
"""
from array import array
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path

from ctp.graph import Graph
from ctp.mandatory import Network
from .raw import Links


@dataclass(frozen=True)
class Roads:
    net: Network
    sites: dict
    vertices: tuple
    chains: tuple
    _offsets: tuple
    _summary: dict

    def offsets(self, e, u):
        """Distances to tails still able to return to entry u if blocked.

        The first one-way segment is included. Its own permission matters
        only for reversing after reaching the next tail.
        """
        graph = self.net.graph
        graph.validate_edge(e)
        graph.validate_vertex(u)
        a, b, _ = graph.edges[e]
        if u == a or u == b:
            values = self._offsets[e][u == b]
            if values:
                return values
        raise ValueError("not a permitted chain departure")

    def expand(self, e, u):
        """All raw physical IDs in permitted travel order, even beyond reversal."""
        self.offsets(e, u)
        chain = self.chains[e]
        return chain if u == self.net.graph.edges[e][0] else chain[::-1]

    def describe(self):
        """Return reproducibility counts and SHA-256 digests.

        Macro graph bytes follow raw.txt format. The other derived hashes
        use LF-terminated rows of space-separated ASCII decimal IDs. Each
        row holds a (site key, raw vertex) pair in key order, a raw vertex
        in macro order, or a chain in stored order, respectively.
        """
        return self._summary.copy()


def _read(path):
    """Hash exactly the bytes parsed into the compact raw link archive."""
    digest = sha256()
    with Path(path).open("rb") as source:
        header = source.readline()
        digest.update(header)
        n, m = map(int, header.split())
        if not (0 < n < 2 ** 32 and 0 <= m < 2 ** 32):
            raise ValueError("invalid raw graph dimensions")
        raw = Links(n)
        for line in source:
            digest.update(line)
            u, v, w, a, b = map(int, line.split())
            if not (0 <= u < n and 0 <= v < n and 0 < w < 2 ** 64
                    and a in (0, 1) and b in (0, 1)):
                raise ValueError("invalid raw segment")
            raw.u.append(u)
            raw.v.append(v)
            raw.cm.append(w)
            raw.fwd.append(a)
            raw.rev.append(b)
    if len(raw.u) != m:
        raise ValueError("wrong segment count")
    return raw, digest.hexdigest()


def _paths(raw, terminals):
    """Peel nonterminal leaves and trace each remaining site component.

    At a leaf, the XOR of incident physical IDs is its unique edge. At a
    degree-two vertex, removing the entering ID by XOR gives the exit.
    Thus only the retained junctions and terminals need adjacency lists.
    """
    degree = array("I", [0]) * raw.n
    incident = array("I", [0]) * raw.n
    active = bytearray(len(raw.u))
    for e, (u, v) in enumerate(zip(raw.u, raw.v)):
        if u == v:
            continue
        active[e] = 1
        degree[u] += 1
        degree[v] += 1
        incident[u] ^= e
        incident[v] ^= e
    leaves = array("I", (u for u, d in enumerate(degree) if d == 1 and u not in terminals))
    while leaves:
        u = leaves.pop()
        if not degree[u]:  # both ends of a single remaining edge were queued
            continue
        e = incident[u]
        v = raw.v[e] if u == raw.u[e] else raw.u[e]
        active[e] = 0
        degree[u] = 0
        degree[v] -= 1
        incident[v] ^= e
        if degree[v] == 1 and v not in terminals:
            leaves.append(v)

    adj = {u: [] for u, d in enumerate(degree) if d > 2 or u in terminals}
    for e, live in enumerate(active):
        if live:
            u, v = raw.u[e], raw.v[e]
            if u in adj:
                adj[u].append(e)
            if v in adj:
                adj[v].append(e)

    paths = []
    seen = set(terminals)
    todo = list(terminals)
    while todo:
        a = todo.pop()
        for first in adj[a]:
            if not active[first]:
                continue
            u, e = a, first
            chain, cm, forward, reverse = [], 0, 1, 1
            while True:
                active[e] = 0
                chain.append(e)
                cm += raw.cm[e]
                if u == raw.u[e]:
                    forward &= raw.fwd[e]
                    reverse &= raw.rev[e]
                    u = raw.v[e]
                else:
                    forward &= raw.rev[e]
                    reverse &= raw.fwd[e]
                    u = raw.u[e]
                if u in adj:
                    break
                e ^= incident[u]
            if a == u:  # no simple route between retained vertices can use it
                continue
            if u not in seen:
                seen.add(u)
                todo.append(u)
            if a < u:
                paths.append((a, u, tuple(chain), cm, forward, reverse))
            else:
                paths.append((u, a, tuple(reversed(chain)), cm, reverse, forward))
    paths.sort()  # no two distinct chains start with the same physical ID
    return tuple(sorted(seen)), paths


def _prefix(raw, steps):
    tails, cm = [], 0
    for e in steps:
        tails.append(cm)
        if not (raw.fwd[e] and raw.rev[e]):
            break
        cm += raw.cm[e]
    return tuple(tails)


def _digest(rows):
    h = sha256()
    for row in rows:
        h.update((" ".join(map(str, row)) + "\n").encode("ascii"))
    return h.hexdigest()


def load(path, sites):
    """Load raw.txt with distinct integer site keys mapped to raw vertex IDs."""
    raw, raw_sha = _read(path)
    if (not isinstance(sites, dict) or not sites
            or any(type(k) is not int or type(v) is not int or not 0 <= v < raw.n
                   for k, v in sites.items())
            or len(set(sites.values())) != len(sites)):
        raise ValueError("expected distinct sites with valid raw vertices")
    vertices, paths = _paths(raw, set(sites.values()))
    dense = {u: i for i, u in enumerate(vertices)}
    located = {k: dense[v] for k, v in sorted(sites.items())}
    chains = tuple(p[2] for p in paths)
    offsets = tuple((_prefix(raw, chain) if f else (),
                     _prefix(raw, reversed(chain)) if b else ())
                    for _, _, chain, _, f, b in paths)
    flags = [(f, b) for _, _, _, _, f, b in paths]
    edges = [(dense[a], dense[b], w) for a, b, _, w, _, _ in paths]
    raw_n, raw_m = raw.n, len(raw.u)
    del raw, paths, dense
    graph = Graph(len(vertices), edges)

    def macro_rows():
        yield graph.n, len(edges)
        for edge, pair in zip(edges, flags):
            yield *edge, *pair

    summary = {
        "raw_sha256": raw_sha, "raw_vertices": raw_n, "raw_edges": raw_m,
        "sites": len(sites), "sites_sha256": _digest(sorted(sites.items())),
        "vertices": graph.n, "vertices_sha256": _digest((u,) for u in vertices),
        "edges": len(edges), "macro_sha256": _digest(macro_rows()),
        "retained_segments": sum(map(len, chains)), "chains_sha256": _digest(chains),
        "max_chain_segments": max(map(len, chains), default=0),
        "two_way": flags.count((1, 1)), "one_way": sum(f != b for f, b in flags),
        "neither_direction": flags.count((0, 0)),
    }
    return Roads(Network(graph, flags), located, vertices, chains, offsets, summary)
