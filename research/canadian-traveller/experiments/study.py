"""Independent route auditing and input handling for the Puerto Rico study."""
import csv
import hashlib
from heapq import heappop, heappush
from pathlib import Path

from ctp.graph import Graph

ROOT = Path(__file__).resolve().parent
ROAD = ROOT / "roads" / "local"
LOCAL = ROOT / "local"
REPLICATES = 16
BUDGET = 88


def rows(table, directory=ROAD):
    with (directory / f"{table}.tsv").open(encoding="utf-8") as f:
        yield from csv.DictReader(f, delimiter="\t")


def road_graph(directory=ROAD):
    n = sum(1 for _ in rows("nodes", directory))
    edges, flags = [], []
    for row in rows("edges", directory):
        edges.append(tuple(int(row[k]) for k in ("u","v","cm")))
        flags.append((int(row["forward"]), int(row["reverse"])))
    return Graph(n, edges), flags


def write_runner_graph(graph, path):
    with path.open("w") as f:
        print(graph.n, len(graph.edges), file=f)
        for edge in graph.edges:
            print(*edge, file=f)


def endpoints(sites):
    return sorted({int(h["node"]) for h in sites})


def project(g, flags, cases):
    """Restrict to reversible chains without moving sites or rematching closures."""
    live = [e for e, pair in enumerate(flags) if pair == (1,1)]
    ids = {e:i for i,e in enumerate(live)}
    graph = Graph(g.n,(g.edges[e] for e in live))
    closed = {case:frozenset(ids[e] for e in group if e in ids)
              for case,group in cases.items()}
    return graph, [flags[e] for e in live], closed


def scenarios(reports, alternatives):
    reports = list(reports)
    swap = {}
    for a in alternatives:
        i = int(a["report"])
        if float(a["meters"]) <= 50 and a["way"] != reports[i]["way"]:
            swap.setdefault(i, int(a["edge"]))
    def closed(rs, criterion="edge50"):
        return frozenset(int(r[criterion]) for r in rs if int(r[criterion]) >= 0)
    cases = {f"pool{d}": closed(reports, f"edge{d}") for d in (50,25,100)}
    for stamp in sorted({r["date"] for r in reports}):
        cases[stamp] = closed(r for r in reports if r["date"] == stamp)
    cases["strict50"] = closed(r for r in reports if r["ambiguous"] == "0")
    cases["alternate50"] = frozenset(
        swap.get(i, int(r["edge50"])) if r["ambiguous"] == "1" else int(r["edge50"])
        for i, r in enumerate(reports) if int(r["edge50"]) >= 0)
    cases["clear"] = frozenset()
    return cases


def reverse_dist(g, flags, t, closed):
    """Offline Dijkstra from t using reversed arcs. None means unreachable."""
    result = [None]*g.n
    result[t] = 0
    todo = [(0,t)]
    while todo:
        d, u = heappop(todo)
        if result[u] != d:
            continue
        for v, length, e in g.adj[u]:
            if e in closed:
                continue
            if flags is not None and not flags[e][int(v != g.edges[e][0])]:
                continue
            nd = d + length
            if result[v] is None or nd < result[v]:
                result[v] = nd
                heappush(todo,(nd,v))
    return result


def seed_for(s,t,j):
    key = f"ctp-pr-v1/{s}/{t}/{j}".encode("ascii")
    return int.from_bytes(hashlib.sha256(key).digest()[:8], "big")


def decode(line, job):
    fields = list(map(int, line.split()))
    if len(fields) < 4:
        raise ValueError("truncated runner response")
    request, cost, failures, n = fields[:4]
    steps = fields[4:]
    if (request != job or n != len(steps) or cost < 0 or 0 in steps
            or sum(x < 0 for x in steps) != failures):
        raise ValueError("invalid runner response")
    return cost, failures, steps


def walk_cost(g, flags, s, t, closed, steps):
    """Check signed physical edge IDs, endpoints, statuses, length, direction."""
    pos, cost, seen, against = s, 0, set(), 0
    for x in steps:
        e = abs(x)-1
        g.validate_edge(e)
        u, v, w = g.edges[e]
        if pos == t or pos not in (u,v) or (x < 0) != (e in closed) or e in seen:
            raise ValueError("invalid trace")
        if x < 0:
            seen.add(e)
            continue
        if not flags[e][int(pos != u)]:
            against += 1
        pos = v if pos == u else u
        cost += w
    if pos != t:
        raise ValueError("incomplete trace")
    return cost, len(seen), against
