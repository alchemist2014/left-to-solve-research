"""Pure transformations for the local road atlas. Lengths stay integer cm."""
from itertools import permutations
import json

from experiments.shared.model import require


def packed(data):
    result = json.dumps(data, ensure_ascii=False, allow_nan=False, separators=(",", ":"))
    # Safe text for an application/json script element.
    return (result.replace("&", r"\u0026").replace("<", r"\u003c")
            .replace(">", r"\u003e").replace("\u2028", r"\u2028")
            .replace("\u2029", r"\u2029"))


def labels(rows, keys):
    """Preserve both city descriptions at a common snapped road node."""
    correct = {"Bayamon": "Bayamón", "Manati": "Manatí", "Mayaguez": "Mayagüez",
               "German": "Germán", "Susua": "Susúa"}
    names = {k: [] for k in keys}
    for key, city in rows:
        key = int(key)
        require(key in names and isinstance(city, str) and city.strip(), "unknown site")
        name = " ".join(correct.get(w, w) for w in city.title().split())
        if name not in names[key]:
            names[key].append(name)
    require(all(names.values()), "missing inventory row")
    return {k: " / ".join(group) for k, group in names.items()}


def position(lon, lat):
    """Local equirectangular display grid, metres rounded for drawing only."""
    return round((lon+67.5)*105750), round((18.6-lat)*110700)


def index_pairs(sites, rows, optional=False):
    by_pair = {}
    for s, t, d, w, path in rows:
        require((s, t) not in by_pair and type(d) is type(w) is int and d > 0,
                "duplicate pair or invalid distance")
        require(isinstance(path, list) and
                ((optional and w == -1 and not path) or (d <= w <= 2*d and path)),
                "cost or witness inconsistent")
        by_pair[s, t] = d, w, path
    require(by_pair.keys() == set(permutations(sites, 2)), "incomplete panel")
    return by_pair

def summarize(costs):
    """Over guaranteed journeys only. Keep the subset explicit."""
    pairs = [(d, w) for d, w in costs if w >= 0]
    n = len(pairs)
    require(n > 0, "no feasible journeys")
    extra = sorted(w-d for d, w in pairs)
    return {"served": n, "shortest": extra.count(0), "mean": sum(extra)/n,
            "p95": extra[(95*n-1)//100], "max": extra[-1]}


def build_cover(roads, reports, cap):
    owner, items = {}, []
    for e, start, count in reports:
        require(all(type(x) is int for x in (e, start, count)) and
                0 <= e < len(roads), "invalid report")
        segments = roads[e][2]
        require(start >= 0 and count > 0 and start+count <= len(segments),
                "report bounds")
        length = sum(cm for _, cm, _ in segments[start:start+count])
        require(count == 1 or cap == -1 or length <= cap, "oversized interval")
        for i in range(start, start+count):
            # These particular archived minima use disjoint intervals.
            require((e, i) not in owner, "ambiguous interval membership")
            owner[e, i] = len(items)
        items.append([e, start, count, length])
    return owner, items


def baseline(roads, dist, s, t):
    """Informed shortest clear path from the target column of the audit."""
    path = []
    x = s
    while x != t:
        d, e, _ = dist[x]
        require(0 <= e < len(roads), "missing shortest step")
        u, v, steps = roads[e]
        require(x in (u, v), "discontinuous shortest path")
        bit = 1 if x == u else 2
        require(all(perm & bit for _, _, perm in steps), "forbidden baseline")
        x = v if x == u else u
        length = sum(cm for _, cm, _ in steps)
        require(length > 0 and dist[x][0] + length == d, "shortest path mismatch")
        path.append(e)
    return path


def assess(roads, dist, changes, s, t, path, paid):
    """Replay every possible on-path failure and retain the largest ratio.

    Only unreported positions whose failure still leaves s-t connected
    enter the maximum. An early report permits an informed route. For a
    disclosure at the attempted step, a degree-two chain either allows
    retracing to its entry or has no exit. Search in the original units
    and compare ratios by cross multiplication. A first tie wins.
    """
    elapsed, x, seen = 0, s, {s}
    required, worst = {}, []
    best_num, best_den = 0, 1
    direct = dist[s][0]
    for e in path:
        require(type(e) is int and 0 <= e < len(roads), "bad edge")
        u, v, steps = roads[e]
        require(x in (u, v), "path jump")
        d, first, delta = dist[x]
        reroute = d if first != e else (-1 if delta < 0 else d+delta)
        gap = changes.get(e, 0)
        informed = direct + gap
        forward = x == u
        indices = range(len(steps)) if forward else range(len(steps)-1, -1, -1)
        offset, reversible = 0, True
        for j in indices:
            _, cm, permissions = steps[j]
            if not permissions & (1 if forward else 2):
                raise ValueError("forbidden step")
            if gap >= 0:
                total = elapsed + 2*offset + reroute
                if not reversible or reroute < 0 or total > 2*informed:
                    if (e, j) not in paid:
                        raise ValueError("missing required report")
                    required[paid[e, j]] = None
                elif (e, j) not in paid and total*best_den > informed*best_num:
                    require(total >= informed, "recovery below shortest distance")
                    best_num, best_den = total, informed
                    worst = [e, j, elapsed+offset, offset, reroute, informed]
            reversible = reversible and permissions == 3
            offset += cm
        x = v if forward else u
        require(x not in seen, "route cycle")
        seen.add(x)
        elapsed += offset
    require(x == t and direct <= elapsed <= 2*direct, "wrong endpoint or clear cost")
    return elapsed, list(required), worst


class PathBook:
    """Lossless dictionary of frequent subpaths, cut by stable chain ID."""
    def __init__(self):
        self.used = set()
        self.paths, self.chunks = [], []
        self._paths, self._chunks = {}, {}

    def add(self, path):
        key = tuple(path)
        require(key, "missing route")
        if key not in self._paths:
            self.used.update(path)
            chunks, start = [], 0
            for i, edge in enumerate(path, 1):
                if edge % 32 == 0 or i == len(path):
                    part = key[start:i]
                    if part not in self._chunks:
                        self._chunks[part] = len(self.chunks)
                        self.chunks.append(part)
                    chunks.append(self._chunks[part])
                    start = i
            self._paths[key] = len(self.paths)
            self.paths.append(chunks)
            require(self.expand(self._paths[key]) == list(path), "failed to encode route")
        return self._paths[key]

    def expand(self, key):
        return [e for idx in self.paths[key] for e in self.chunks[idx]]
