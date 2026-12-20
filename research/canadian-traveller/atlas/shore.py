"""Recover the main island, contextual streets and study paths from one PBF."""
from itertools import chain
from pathlib import Path
from tempfile import TemporaryDirectory

from experiments.shared.model import require, RAW_SHA
from .derive import position


def stitch(ways):
    """Stitch directed coastline ways by OSM node identity before rounding."""
    tails = {w[0][0]: w for w in ways}
    require(len(tails) == len(ways), "duplicate coastline start")
    rings = []
    for way in ways:
        if way[0][0] not in tails:
            continue
        ring = list(tails.pop(way[0][0]))
        while ring[-1][0] != ring[0][0]:
            nxt = tails.pop(ring[-1][0], None)
            require(nxt and nxt[0] == ring[-1], "open coastline")
            ring.extend(nxt[1:])
        require(ring[0] == ring[-1], "moved coastline node")
        rings.append(ring)
    return rings


def simplify(points, tol):
    """Douglas-Peucker reduction, only for context layers in map metres."""
    if len(points) < 3:
        return points
    last = len(points)-1
    keep, todo = {0, last}, [(0, last)]
    while todo:
        a, b = todo.pop()
        x, y = points[a]
        u, v = points[b][0]-x, points[b][1]-y
        length2 = u*u + v*v or 1
        cut = None
        high = tol*tol
        for i in range(a+1, b):
            dx, dy = points[i][0]-x, points[i][1]-y
            t = min(1, max(0, (dx*u + dy*v)/length2))
            score = (dx-t*u)**2 + (dy-t*v)**2
            if score > high:
                cut, high = i, score
        if cut is not None:
            keep.add(cut)
            todo.extend(((a, cut), (cut, b)))
    return [points[i] for i in sorted(keep)]


def outline(ways):
    from shapely.geometry import Polygon
    rings = []
    for ring in stitch(ways):
        xs = [p[1] for p in ring]
        ys = [p[2] for p in ring]
        if (max(xs) < -67.5 or min(xs) > -65.58 or max(ys) < 17.85 or min(ys) > 18.6):
            continue
        points = simplify([position(lon, lat) for _, lon, lat in ring], 13)
        if len(points) < 4:
            continue
        if not Polygon(points).is_valid:
            # A few narrow inlets fold over at a one-metre display grid.
            raw = [((lon+67.5)*105750, (18.6-lat)*110700) for _, lon, lat in ring]
            polygon = Polygon(raw).simplify(13, preserve_topology=True)
            points = [(round(x, 1), round(y, 1)) for x, y in polygon.exterior.coords]
            require(Polygon(points).is_valid, "invalid shore after simplification")
        rings.append(list(chain.from_iterable(points)))
    return sorted(rings, key=len, reverse=True)


def scan(pbf):
    from experiments.roads.prepare import RoadReader, exclusion, PBF_SHA256
    from experiments.raw import freeze, digest

    require(digest(pbf) == PBF_SHA256, "changed 2018 extract")
    coast, streets = [], [[], []]
    major = {"motorway", "trunk", "primary"}
    minor = {"secondary", "tertiary"}

    class Layers(RoadReader):
        def way(self, w):
            if w.tags.get("natural") == "coastline":
                coast.append([(n.ref, n.lon, n.lat) for n in w.nodes])
            super().way(w)
            highway = w.tags.get("highway")
            if (highway in major or highway in minor) and not exclusion(dict(w.tags)):
                points = [position(n.lon, n.lat) for n in w.nodes]
                if len(points) > 1 and w.nodes[0].lon < -65.58:
                    simplified = simplify(points, 12 if highway in major else 36)
                    streets[int(highway in major)].append(list(chain.from_iterable(simplified)))

    reader = Layers()
    reader.apply_file(str(pbf), locations=True, idx="flex_mem")
    reader.index.clear()
    raw = reader.roads
    raw.finish()
    with TemporaryDirectory() as tmp:
        require(freeze(raw, Path(tmp)/"raw.txt") == RAW_SHA, "inconsistent raw edges")
    return raw, outline(coast), streets


def geography(pbf, keys, roads, used, summary):
    from experiments.deadline_roads import load
    from experiments.shared_audit.reference import DATA
    raw, rings, streets = scan(pbf)
    graph = load(DATA/"raw.txt", keys)
    require(graph.describe() == summary["index"]["chains"], "unexpected contraction")
    require(len(rings[0]) > 1000 and len(roads) == len(graph.chains), "missing map")
    xy = lambda i: position(raw.lon[i], raw.lat[i])
    geometry = {}
    for e in sorted(used):
        u, v, steps = roads[e]
        x = graph.vertices[u]
        line = list(xy(x))
        for j, (i, w, perm) in enumerate(steps):
            a, b = int(raw.u[i]), int(raw.v[i])
            f, r = int(raw.forward[i]), int(raw.reverse[i])
            if x == b:
                a, b, f, r = b, a, r, f
            require(x == a and graph.chains[e][j] == i and raw.cm[i] == w and
                    f+2*r == perm, "broken geographic chain")
            x = b
            line.extend(xy(x))
        require(x == graph.vertices[v], "chain endpoint")
        geometry[e] = line
    return dict(coast=rings, streets=streets, geo=geometry,
                xy={k: xy(node) for k, node in keys.items()})
