"""Rebuild the historical Puerto Rico experiment offline. All data stay local."""
from argparse import ArgumentParser
from array import array
from collections import Counter, defaultdict, deque
import csv
from datetime import datetime
import hashlib
import json
from pathlib import Path
from typing import NamedTuple

import numpy as np
import osmium
from pyproj import Geod
import shapefile


LOCAL = Path(__file__).resolve().parent / "local"
PBF = "puerto-rico-180101.osm.pbf"
PBF_SHA256 = "5f18effa198693148f74c941ceaa22b2fb7718a1691df9e27da405167e549d97"
SHAPE_SHA256 = {
    "Hospitals_PR.cpg": "09fc313075748ce8ead962229ed89c919d5a9ff71974ee725a0b48bb87d975a2",
    "Hospitals_PR.dbf": "43847e81c455529e816b7a1ab81bb158913bb8b60436dda1e8a6801ab34a7856",
    "Hospitals_PR.prj": "98aaf3d1c0ecadf1a424a4536de261c3daf4e373697cb86c40c43b989daf52eb",
    "Hospitals_PR.shp": "21155e037a39b270912209cb4fe71fb80094af76f4589512632388407844b131",
    "Hospitals_PR.shx": "cc6352755533640f86922d4879567d0099fa74a01acfb14eb11fd67819c81cd2",
    "RouteBlocked.cpg": "3ad3031f5503a4404af825262ee8232cc04d4ea6683d42c5dd0a2f2a27ac9824",
    "RouteBlocked.dbf": "8c9983984468cd4ae9ca66f416b624d0d59d128078e3ed08e5862626fcd14f68",
    "RouteBlocked.prj": "a02a27b1d1982c8516d83398e85a3c8b1aef1713c13ef4d84d7bde17430c07c4",
    "RouteBlocked.shp": "d127d8cbd2e5973f41457f39dff91a5f002e3f8791ca8e3d31c7ce032afdb0fe",
    "RouteBlocked.shx": "c413916b7fcc0ee18b6dbe7a9b8337cc825501df91897ea553b2d5250060e24f",
}
GEOD = Geod(ellps="WGS84")
KINDS = frozenset("""
    motorway motorway_link trunk trunk_link primary primary_link secondary secondary_link
    tertiary tertiary_link unclassified residential living_street service road
""".split())
RESTRICTED = frozenset("""
    no private agricultural forestry customers delivery destination permit emergency
    military bus psv restricted
""".split())
NONTHROUGH = frozenset("""
    driveway parking_aisle drive-through drive_through emergency_access busway bsway
""".split())
RADII = (25, 50, 100)


def exclusion(tags):
    """Return the first exclusion reason, using conservative way-level access rules."""
    if tags.get("highway") not in KINDS:
        return "highway_class"
    if tags.get("area") in {"yes", "1", "true"}:
        return "area"
    if tags.get("bridge") in {"collapsed", "impassable"} or tags.get("impassable") == "yes":
        return "impassable"
    if any(tags.get(k, "").lower() in RESTRICTED
           for k in ("access", "vehicle", "motor_vehicle", "motorcar")):
        return "access"
    if tags.get("service", "").lower() in NONTHROUGH:
        return "service"
    return None


def directions(tags):
    """Record the basic permitted directions for diagnostics."""
    v = tags.get("oneway")
    if v in ("-1", "reverse"):
        return False, True
    if v in ("yes", "true", "1") or (
        v is None and (tags.get("highway") == "motorway" or tags.get("junction") == "roundabout")
    ):
        return True, False
    return True, True


class Roads:
    """Dense storage while streaming the OSM ways. Identity comes from node IDs only."""

    def __init__(self):
        self.osm, self.lon, self.lat = array("q"), array("d"), array("d")
        self.u, self.v, self.way, self.part = array("I"), array("I"), array("q"), array("I")
        self.forward, self.reverse = array("B"), array("B")
        self.stats = Counter()

    def node(self, osm, lon, lat):
        self.osm.append(osm)
        self.lon.append(lon)
        self.lat.append(lat)
        return len(self.osm) - 1

    def segment(self, u, v, way, part, forward, reverse):
        if u == v:
            self.stats["repeated_node_segments"] += 1
            return
        self.u.append(u)
        self.v.append(v)
        self.way.append(way)
        self.part.append(part)
        self.forward.append(forward)
        self.reverse.append(reverse)

    def finish(self):
        for k in ("lon", "lat", "u", "v", "way", "part"):
            setattr(self, k, np.asarray(getattr(self, k)))
        if len(self.u) == 0:
            raise ValueError("empty road graph")
        _, _, meters = GEOD.inv(self.lon[self.u], self.lat[self.u], self.lon[self.v], self.lat[self.v])
        if not np.isfinite(meters).all() or max(meters) > 20000:
            raise ValueError("invalid or unexpectedly long road segment")
        self.stats["max_segment_meters"] = float(meters.max())
        self.stats["minimum_clamped_segments"] = int((meters < .005).sum())
        self.cm = np.maximum(1, np.rint(meters * 100)).astype(np.int64)
        self.stats.update(nodes=len(self.osm), segments=len(self.u),
                          one_way_segments=len(self.u) * 2 - sum(self.forward) - sum(self.reverse))


class RoadReader(osmium.SimpleHandler):
    def __init__(self):
        super().__init__()
        self.index = {}
        self.roads = Roads()

    def way(self, w):
        if "highway" not in w.tags:
            return
        r = self.roads
        tags = dict(w.tags)
        reason = exclusion(tags)
        if reason:
            r.stats["excluded_ways_" + reason] += 1
            return
        r.stats["included_ways"] += 1
        f, b = directions(tags)
        previous = None
        for i, n in enumerate(w.nodes):
            if not n.location.valid():
                raise ValueError(f"missing coordinate in way {w.id}")
            node = self.index.get(n.ref)
            if node is None:
                node = r.node(n.ref, n.lon, n.lat)
                self.index[n.ref] = node
            if previous is not None:
                r.segment(previous, node, w.id, i - 1, f, b)
            previous = node


def read_roads(path):
    handler = RoadReader()
    handler.apply_file(str(path), locations=True, idx="flex_mem")
    handler.index.clear()
    handler.roads.finish()
    return handler.roads


class Report(NamedTuple):
    source_row: int
    stamp: str
    lon: float
    lat: float


class Site(NamedTuple):
    source_row: int
    city: str
    lon: float
    lat: float


def digest(path, algorithm="sha256"):
    with path.open("rb") as f:
        return hashlib.file_digest(f, algorithm).hexdigest()


def check_shape_file(path):
    if digest(path) != SHAPE_SHA256[path.name]:
        raise ValueError(f"checksum mismatch for {path.name}")


def source_points(directory):
    for name in SHAPE_SHA256:
        check_shape_file(directory / name)
    reports, sites = [], []
    with shapefile.Reader(str(directory / "RouteBlocked.shp")) as records:
        for row, s in enumerate(records.iterShapeRecords()):
            lon, lat = s.shape.points[0]
            if lon < -65.6 and s.record.symname == "Route Blocked":
                stamp = s.record.DateTimeS
                datetime.strptime(stamp, "%Y-%m-%dT%H:%M:%SZ")
                reports.append(Report(row, stamp, lon, lat))
    with shapefile.Reader(str(directory / "Hospitals_PR.shp")) as records:
        for row, s in enumerate(records.iterShapeRecords()):
            lon, lat = s.shape.points[0]
            rec = s.record
            if (lon < -65.6 and rec.TYPE == "GENERAL ACUTE CARE" and rec.STATUS == "OPEN"
                    and rec.VAL_METHOD != "UNVERIFIED"):
                sites.append(Site(row, rec.CITY, lon, lat))
    if len(reports) != 88 or len(sites) != 62:
        raise ValueError("unexpected source selection")
    return sorted(reports, key=lambda x: (x.stamp, x.source_row)), sorted(sites)


class Snapper:
    """Local ellipsoidal azimuthal equidistant coordinates centred at each query."""

    def __init__(self, r):
        self.r = r
        self.xmin = np.minimum(r.lon[r.u], r.lon[r.v])
        self.xmax = np.maximum(r.lon[r.u], r.lon[r.v])
        self.ymin = np.minimum(r.lat[r.u], r.lat[r.v])
        self.ymax = np.maximum(r.lat[r.u], r.lat[r.v])
        self.multiple_ways = bool(np.any(r.way != r.way[0]))
        self.used = np.zeros(len(r.osm), dtype=bool)
        self.used[r.u] = self.used[r.v] = True

    def inverse(self, lon, lat, nodes):
        return GEOD.inv(np.full(len(nodes), lon, dtype=float), np.full(len(nodes), lat, dtype=float),
                        self.r.lon[nodes], self.r.lat[nodes])

    def node(self, lon, lat):
        r = self.r
        radius = .005
        while True:
            ids = np.flatnonzero(self.used & (r.lon >= lon - radius) & (r.lon <= lon + radius)
                                 & (r.lat >= lat - radius) & (r.lat <= lat + radius))
            if len(ids):
                meters = self.inverse(lon, lat, ids)[2]
                d = float(meters.min())
                if d < radius * 75000:
                    return min(map(int, ids[meters == d]), key=r.osm.__getitem__), d
            radius *= 2

    def xy(self, lon, lat, nodes):
        az, _, d = self.inverse(lon, lat, nodes)
        az = np.radians(az)
        return d * np.sin(az), d * np.cos(az)

    def segments(self, lon, lat):
        """Return nearby segments including all within 100 m and the nearest distinct way."""
        r = self.r
        radius = .005
        while True:
            # Within Puerto Rico one degree exceeds 100 km along either axis.
            # Expand until the edge and distinct-way runner-up have a wide margin.
            ids = np.flatnonzero((self.xmax >= lon - radius) & (self.xmin <= lon + radius)
                                 & (self.ymax >= lat - radius) & (self.ymin <= lat + radius))
            if len(ids):
                ax, ay = self.xy(lon, lat, r.u[ids])
                bx, by = self.xy(lon, lat, r.v[ids])
                dx, dy = bx - ax, by - ay
                den = dx * dx + dy * dy
                t = np.divide(-ax * dx - ay * dy, den, out=np.zeros_like(den), where=den > 0)
                t = np.clip(t, 0, 1)
                d = np.hypot(ax + t * dx, ay + t * dy)
                d = np.where(t == 1, np.hypot(bx, by), d)
                local = d < radius * 75000
                if local.any() and (not self.multiple_ways or len(np.unique(r.way[ids[local]])) > 1):
                    order = np.lexsort((r.part[ids], r.way[ids], d))
                    return [(int(ids[j]), float(d[j])) for j in order]
            radius *= 2


class Chain(NamedTuple):
    vertices: tuple
    edges: tuple
    cm: int
    forward: bool
    reverse: bool


class Graph(NamedTuple):
    nodes: list
    chains: list
    components: dict
    matches: dict


def compress(r, sites, matches):
    """Suppress ordinary degree-two vertices. Each candidate failure stays atomic."""
    anchors = set(sites)
    for e in matches:
        anchors.update((int(r.u[e]), int(r.v[e])))
    adj = [[] for _ in r.osm]
    for e, (u, v) in enumerate(zip(r.u, r.v)):
        adj[u].append(e)
        adj[v].append(e)
    degree = [len(row) for row in adj]
    active = bytearray([1]) * len(r.u)
    leaves = deque(i for i, d in enumerate(degree) if d == 1 and i not in anchors)
    while leaves:
        u = leaves.popleft()
        for e in adj[u]:
            if active[e]:
                active[e] = 0
                v = int(r.v[e] if r.u[e] == u else r.u[e])
                degree[u] -= 1
                degree[v] -= 1
                if degree[v] == 1 and v not in anchors:
                    leaves.append(v)
    keep = anchors | {i for i, d in enumerate(degree) if d > 2}
    chains = []
    links = defaultdict(list)
    for start in sorted(keep, key=r.osm.__getitem__):
        for first in adj[start]:
            if not active[first]:
                continue
            u, e = start, first
            path, edges = [start], []
            cm, forward, reverse = 0, True, True
            while True:
                active[e] = 0
                edges.append(e)
                cm += int(r.cm[e])
                if u == r.u[e]:
                    u = int(r.v[e])
                    forward &= bool(r.forward[e])
                    reverse &= bool(r.reverse[e])
                else:
                    u = int(r.u[e])
                    forward &= bool(r.reverse[e])
                    reverse &= bool(r.forward[e])
                path.append(u)
                if u in keep:
                    break
                e = next(edge for edge in adj[u] if active[edge])
            if start == u:
                continue
            chains.append(Chain(tuple(path), tuple(edges), cm, forward, reverse))
            links[start].append(u)
            links[u].append(start)

    # Retain even isolated anchors. Unanchored components have no scenario endpoint.
    seen = set()
    groups = []
    for start in sorted(anchors, key=r.osm.__getitem__):
        if start in seen:
            continue
        group, queue = [], [start]
        seen.add(start)
        while queue:
            u = queue.pop()
            group.append(u)
            for v in links[u]:
                if v not in seen:
                    seen.add(v)
                    queue.append(v)
        groups.append(group)
    groups.sort(key=lambda group: (-len(group), min(r.osm[i] for i in group)))
    components = {u: k for k, group in enumerate(groups) for u in group}
    nodes = sorted(seen, key=r.osm.__getitem__)
    chains = [c for c in chains if c.vertices[0] in seen]
    chains.sort(key=lambda c: (r.osm[c.vertices[0]], r.osm[c.vertices[-1]], c.edges[0]))
    remap = {c.edges[0]: i for i, c in enumerate(chains)
             if len(c.edges) == 1 and c.edges[0] in matches}
    if remap.keys() != matches:
        raise ValueError("compression lost a failure candidate")
    return Graph(nodes, chains, components, remap)


def write_tsv(directory, name, header, rows):
    with (directory / (name + ".tsv")).open("w", encoding="utf-8", newline="") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(header.split())
        writer.writerows(rows)


def coord(x):
    return f"{x:.7f}"


def distance(x):
    return f"{x:.6f}"


def export_graph(r, g, dense, directory):
    write_tsv(directory, "nodes", "id osm lon lat component",
              ((dense[i], r.osm[i], coord(r.lon[i]), coord(r.lat[i]), g.components[i])
               for i in g.nodes))
    write_tsv(directory, "edges", "u v cm forward reverse segments first_way first_part",
              ((dense[c.vertices[0]], dense[c.vertices[-1]], c.cm, int(c.forward), int(c.reverse),
                len(c.edges), r.way[c.edges[0]], r.part[c.edges[0]]) for c in g.chains))
    write_tsv(directory, "polylines", "edge coordinates",
              ((i, " ".join(f"{coord(r.lon[u])},{coord(r.lat[u])}" for u in c.vertices))
               for i, c in enumerate(g.chains)))


def report_rows(r, g, reports, snaps):
    for i, (x, nearby) in enumerate(zip(reports, snaps)):
        e, d = nearby[0]
        other = next((dist for j, dist in nearby if r.way[j] != r.way[e]), None)
        assigned = [g.matches[e] if d <= radius else -1 for radius in RADII]
        counts = [sum(dist <= radius for _, dist in nearby) for radius in RADII]
        ways = [len({r.way[j] for j, dist in nearby if dist <= radius}) for radius in RADII]
        ambiguous = other is not None and other <= 100 and other - d <= 5
        yield (i, x.stamp[:10], x.lon, x.lat, assigned[-1], distance(d), *assigned, *counts, *ways,
               int(ambiguous), distance(other) if other is not None else "",
               distance(other - d) if other is not None else "", r.way[e], r.part[e],
               x.source_row, x.stamp)


def prepare(r, reports, sites, directory):
    s = Snapper(r)
    snaps = [s.segments(x.lon, x.lat) for x in reports]
    locations = [s.node(x.lon, x.lat) for x in sites]
    candidates = {j for row in snaps for j, d in row if d <= 100}
    del s
    g = compress(r, {u for u, _ in locations}, candidates)
    dense = {u: i for i, u in enumerate(g.nodes)}
    export_graph(r, g, dense, directory)
    rows = list(report_rows(r, g, reports, snaps))
    write_tsv(directory, "reports",
              "id date lon lat edge meters edge25 edge50 edge100 segments25 segments50 segments100 "
              "ways25 ways50 ways100 ambiguous next_way_meters gap_meters way part source_row stamp",
              rows)
    write_tsv(directory, "alternatives", "report rank edge meters way part",
              ((i, k, g.matches[e], distance(d), r.way[e], r.part[e])
               for i, nearby in enumerate(snaps) for k, (e, d) in enumerate(nearby) if d <= 100))
    write_tsv(directory, "hospitals", "id city lon lat node meters source_row component",
              ((i, x.city, x.lon, x.lat, dense[u], distance(d), x.source_row, g.components[u])
               for i, (x, (u, d)) in enumerate(zip(sites, locations))))
    stats = {
        "raw": dict(r.stats),
        "compressed": {
            "nodes": len(g.nodes),
            "edges": len(g.chains),
            "raw_segments_kept": sum(len(c.edges) for c in g.chains),
            "directed_only": sum(c.forward != c.reverse for c in g.chains),
            "neither_direction": sum(not c.forward and not c.reverse for c in g.chains),
            "components_by_vertices": dict(Counter(g.components.values())),
        },
        "reports": {
            "total": len(reports),
            "by_utc_date": dict(Counter(x.stamp[:10] for x in reports)),
            "matches": {str(n): sum(row[0][1] <= n for row in snaps) for n in RADII},
            "distinct_primary_segments": {
                str(n): len({row[0][0] for row in snaps if row[0][1] <= n}) for n in RADII},
            "distinct_candidate_segments": len(candidates),
            "ambiguous": sum(row[15] for row in rows),
            "max_meters": max(row[0][1] for row in snaps),
        },
        "hospitals": {
            "total": len(sites),
            "by_component": dict(Counter(g.components[u] for u, _ in locations)),
            "distinct_vertices": len(set(u for u, _ in locations)),
            "max_meters": max(d for _, d in locations),
        },
    }
    return stats


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="directory containing the pinned historical inputs")
    args = parser.parse_args()
    pbf = args.source / PBF
    if digest(pbf) != PBF_SHA256:
        raise ValueError("wrong OSM snapshot")
    with osmium.io.Reader(str(pbf)) as reader:
        stamp = reader.header().get("osmosis_replication_timestamp")
    reports, sites = source_points(args.source)
    roads = read_roads(pbf)
    print("Input checks passed. Building the compressed graph.", flush=True)
    LOCAL.mkdir(exist_ok=True)
    stats = prepare(roads, reports, sites, LOCAL)
    stats["snapshot"] = stamp
    stats["sha256"] = {p: digest(LOCAL / p) for p in (
        "nodes.tsv", "edges.tsv", "polylines.tsv", "reports.tsv", "alternatives.tsv", "hospitals.tsv")}
    summary = json.dumps(stats, sort_keys=True, indent=2)
    (LOCAL / "summary.json").write_text(summary + "\n")
    print(summary)


if __name__ == "__main__":
    main()
