"""Check local tables, then compare four distance fields to the raw graph."""
from argparse import ArgumentParser
from collections import defaultdict
import csv
from heapq import heappop, heappush
from itertools import pairwise, zip_longest
import json
from math import cos, hypot, radians, sin
from pathlib import Path
from typing import NamedTuple

from prepare import GEOD, LOCAL, PBF, PBF_SHA256, RADII, digest, read_roads


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rows(directory, name):
    with (directory / (name + ".tsv")).open(encoding="utf-8") as f:
        yield from csv.DictReader(f, delimiter="\t")


def point(row):
    return float(row["lon"]), float(row["lat"])


def segment_distance(p, a, b):
    # Use perpendicular distance from the origin to the projected line,
    # or the endpoint distance if the perpendicular misses the segment.
    def xy(q):
        angle, _, d = GEOD.inv(*p, *q)
        return d * sin(radians(angle)), d * cos(radians(angle))
    x, y = xy(a)
    u, v = xy(b)
    dx, dy = u - x, v - y
    if x * dx + y * dy >= 0:
        return hypot(x, y)
    if u * dx + v * dy <= 0:
        return hypot(u, v)
    return abs(x * v - u * y) / hypot(dx, dy)


class Edge(NamedTuple):
    u: int
    v: int
    cm: int
    forward: int
    reverse: int
    segments: int
    first_way: int
    first_part: int


class Graph(NamedTuple):
    nodes: list
    edges: list
    sites: list
    blocked: set
    candidates: set


def inspect(directory):
    nodes, coords, component = [], [], []
    for i, row in enumerate(rows(directory, "nodes")):
        require(int(row["id"]) == i, "nondense node ID")
        nodes.append(int(row["osm"]))
        coords.append(point(row))
        component.append(int(row["component"]))
    require(nodes and nodes == sorted(set(nodes)), "OSM ID ordering or uniqueness")
    edges = []
    last = (-1, -1)
    records = zip_longest(rows(directory, "edges"), rows(directory, "polylines"))
    for i, (row, line) in enumerate(records):
        require(row and line and int(line["edge"]) == i, "geometry indexing")
        e = Edge(*(int(row[key]) for key in Edge._fields))
        require(0 <= e.u < e.v < len(nodes) and last <= (e.u, e.v), "edge endpoints")
        last = e.u, e.v
        require(component[e.u] == component[e.v], "component mismatch")
        require(e.forward in (0, 1) and e.reverse in (0, 1), "direction flags")
        path = [tuple(map(float, s.split(","))) for s in line["coordinates"].split()]
        require(path[0] == coords[e.u] and path[-1] == coords[e.v], f"geometry endpoints {i}")
        require(len(path) == e.segments + 1, f"geometry count {i}")
        cm = sum(max(1, round(GEOD.inv(*a, *b)[2] * 100)) for a, b in pairwise(path))
        require(cm == e.cm > 0, f"geodesic length {i}")
        edges.append(e)
    reports = list(rows(directory, "reports"))
    alternatives = defaultdict(list)
    for a in rows(directory, "alternatives"):
        i, j, d = int(a["report"]), int(a["edge"]), float(a["meters"])
        require(0 <= i < len(reports) and 0 <= j < len(edges), "alternative indexing")
        e = edges[j]
        require(int(a["rank"]) == len(alternatives[i]), "alternative order")
        require(e.segments == 1 and e.first_way == int(a["way"])
                and e.first_part == int(a["part"]), "candidate identity")
        actual = segment_distance(point(reports[i]), coords[e.u], coords[e.v])
        require(abs(d - actual) <= 1e-6 and d <= 100, "candidate distance")
        alternatives[i].append((d, j))
    blocked = set()
    for i, row in enumerate(reports):
        require(int(row["id"]) == i and row["date"] == row["stamp"][:10], "report indexing")
        near = alternatives[i]
        require([d for d, _ in near] == sorted(d for d, _ in near), "candidate ranking")
        d = float(row["meters"])
        require((bool(near) and d == near[0][0]) if d <= 100 else not near, "primary offset")
        for n in RADII:
            selected = [j for dist, j in near if dist <= n]
            require(int(row[f"segments{n}"]) == len(selected), "segment count")
            require(int(row[f"ways{n}"]) == len({edges[j].first_way for j in selected}), "way count")
            require(int(row[f"edge{n}"]) == (selected[0] if selected else -1), "match threshold")
        require(row["edge"] == row["edge100"], "primary edge ID")
        if near:
            blocked.add(near[0][1])
        ambiguous = len({edges[j].first_way for dist, j in near if dist <= d + 5}) > 1
        require(int(row["ambiguous"]) == int(ambiguous), "distinct-way gap")
    sites = []
    for i, row in enumerate(rows(directory, "hospitals")):
        j = int(row["node"])
        require(int(row["id"]) == i and 0 <= j < len(nodes), "hospital indexing")
        require(component[j] == int(row["component"]), "hospital component")
        d = GEOD.inv(*point(row), *coords[j])[2]
        require(abs(float(row["meters"]) - d) <= 1e-6, "hospital offset")
        sites.append(j)
    candidates = {j for group in alternatives.values() for _, j in group}
    return Graph(nodes, edges, sites, blocked, candidates)


def adjacency(n, records):
    adj = [[] for _ in range(n)]
    for i, (u, v, cm, f, b) in enumerate(records):
        adj[u].append((int(v), int(cm), f, i))
        adj[v].append((int(u), int(cm), b, i))
    return adj


def distances(adj, root, directed, blocked):
    result = [None] * len(adj)
    result[root] = 0
    queue = [(0, root)]
    while queue:
        d, u = heappop(queue)
        if result[u] != d:
            continue
        for v, cm, allowed, e in adj[u]:
            if (directed and not allowed) or e in blocked:
                continue
            nd = d + cm
            if result[v] is None or nd < result[v]:
                result[v] = nd
                heappush(queue, (nd, v))
    return result


def compare(graph, raw):
    keys = {(graph.edges[i].first_way, graph.edges[i].first_part): i for i in graph.candidates}
    require(len(keys) == len(graph.candidates), "nonunique raw candidate")
    raw_ids = {}
    for i, key in enumerate(zip(raw.way, raw.part)):
        if key not in keys:
            continue
        j = keys[key]
        require(j not in raw_ids, "duplicate raw candidate")
        raw_ids[j] = i
        u, v = raw.osm[raw.u[i]], raw.osm[raw.v[i]]
        f, b = raw.forward[i], raw.reverse[i]
        if u > v:
            u, v, f, b = v, u, b, f
        e = graph.edges[j]
        require((u, v, raw.cm[i], f, b) ==
                (graph.nodes[e.u], graph.nodes[e.v], e.cm, e.forward, e.reverse),
                f"raw candidate mismatch at edge {j}")
    require(raw_ids.keys() == graph.candidates, "raw candidate mapping")
    bad = {raw_ids[j] for j in graph.blocked}
    lookup = {osm: i for i, osm in enumerate(raw.osm)}
    mapping = [lookup[osm] for osm in graph.nodes]
    del lookup
    slim = adjacency(len(mapping), (e[:5] for e in graph.edges))
    full = adjacency(len(raw.osm), zip(raw.u, raw.v, raw.cm, raw.forward, raw.reverse))
    root = min(graph.sites)
    counts = {}
    for directed, kind in ((False, "undirected"), (True, "directed")):
        for closed, state in ((False, "open"), (True, "closed")):
            a = distances(slim, root, directed, graph.blocked if closed else set())
            b = distances(full, mapping[root], directed, bad if closed else set())
            require(all(a[i] == b[j] for i, j in enumerate(mapping)), f"{kind} {state} distances")
            counts[f"{kind}_{state}"] = sum(x is not None for x in a)
    return counts


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="directory containing the archived OSM PBF")
    args = parser.parse_args()
    summary = json.loads((LOCAL / "summary.json").read_text())
    for name, sha in summary["sha256"].items():
        require(digest(LOCAL / name) == sha, f"{name} checksum")
    graph = inspect(LOCAL)
    print(f"Checked {len(graph.edges)} geometries and {len(graph.sites)} sites.", flush=True)
    pbf = args.source / PBF
    require(digest(pbf) == PBF_SHA256, "wrong OSM snapshot")
    counts = compare(graph, read_roads(pbf))
    print(f"Verified {len(graph.candidates)} candidate identities against raw segments.")
    print(f"Verified distances from vertex {min(graph.sites)} to all {len(graph.nodes)} retained vertices.")
    print("Reachable counts", counts)


if __name__ == "__main__":
    main()
