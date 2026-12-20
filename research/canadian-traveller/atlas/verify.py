"""Check every ring plus the fixed model facts in an assembled payload."""
import argparse
from collections import Counter
from pathlib import Path
from hashlib import sha256
from .derive import packed, summarize
from .study_check import verify_study

from experiments.shared_audit.verify import parse, require

EXPECTED = {
    "individual": (533, 533, 2533041, 0, 26, 58694),
    "100m": (304, 642, 2427569, 52, 42, 36868),
    "250m": (188, 648, 2668493, 8, 69, 24623),
    "500m": (156, 724, 3006029, 0, 76, 23249),
    "full": (133, 985, 3857837, 0, 86, 19727)
}


PIN = "14be5e78f5e6ad3bb5cb1bdfc5ade6b7ee3bfe0a6ab06b8f49388b394517ee4a"


EXPANDED = "d11e24c425d92bf0af3b33e835ffd4aad694a6121ecb5c60abe40e2d64dd52fe"


def checked_bytes(blob):
    require(sha256(blob).hexdigest() in (PIN, EXPANDED), "atlas payload digest differs")
    data = parse(blob)
    if "study" in data:
        core = {k: v for k, v in data.items() if k != "study"}
        require(sha256(packed(core).encode()).hexdigest() == PIN, "original panel changed")
    return data


def verify_tables(data):
    """Structural checks complement the byte pin. They do not reprove the LP bounds."""
    sites = sorted(map(int, data["names"]))
    pairs = [(a, b) for a in sites for b in sites if a != b]
    require([(s, t) for s, t, d, path in data["base"]] == pairs, "pair order")
    require(len(data["disconnect"]) == len(pairs) and
            sum(n > 0 for n in data["disconnect"]) == 3238 and
            sum(data["disconnect"]) == 24627, "lost trips")
    require(set(data["plans"]) == set(EXPECTED) | {"none"}, "missing price")
    for path in data["paths"]:
        require(path and all(0 <= j < len(data["chunks"]) for j in path),
                "invalid chunk index")
    for chunk in data["chunks"]:
        require(chunk and all(str(e) in data["geo"] for e in chunk), "missing chain")
    for p in data["plans"].values():
        cover = set()
        for edge, start, count, cm in p["reports"]:
            line = data["geo"].get(str(edge), [])
            require(start >= 0 and count > 0 and cm > 0 and
                    2*(start+count+1) <= len(line), "invalid report span")
            positions = {(edge, j) for j in range(start, start+count)}
            require(positions.isdisjoint(cover), "overlapping reports")
            cover |= positions
        paired = zip(data["base"], p["trips"], strict=True)
        require(summarize((b[2], row[0]) for b, row in paired) == p["stats"],
                "inconsistent summary")
        for row in p["trips"]:
            w, path, used, stress = row[:4]
            if w < 0:
                continue
            require(0 <= path < len(data["paths"]), "bad reported path")
            edges = {e for i in data["paths"][path] for e in data["chunks"][i]}
            require(len(set(used)) == len(used) and all(
                    0 <= j < len(p["reports"]) and p["reports"][j][0] in edges for j in used),
                    "unrelated check")
            if stress:
                e, pos = stress[:2]
                require(e in edges and (e, pos) not in cover, "unrelated stress case")


def verify(data):
    from shapely.geometry import Polygon
    verify_tables(data)
    require(len(data["coast"]) == 372, "shore extent")
    for i, line in enumerate(data["coast"]):
        require(Polygon(zip(line[::2], line[1::2], strict=True)).is_valid,
                "invalid shore ring " + str(i))
    require(len(data["names"]) == 61 and len(data["base"]) == 3660, "site coverage")
    require(data["names"]["51048"] == "Monacillo Urbano / San Juan", "common node")
    require(sum(row[2] for row in data["base"]) == 25060707947, "direct sum")
    for label, expected in EXPECTED.items():
        p = data["plans"][label]
        c = p["scope"]
        used = Counter(i for row in p["trips"] for i in row[2])
        require((len(p["reports"]), c["positions"], c["length"], c["exceptions"],
                 c["whole"], sum(used.values())) == expected, "aggregate mismatch")
        require(p["uses"] == [used[j] for j in range(expected[0])], "check uses")
    verify_paths(data)
    if "study" in data:
        verify_study(data, data["study"])
        print("Verified all 61,920 budgets and three trip allocations")


def verify_paths(data):
    count = 0
    for i, (s, t, d, direct) in enumerate(data["base"]):
        require(0 <= direct < len(data["paths"]), "bad direct path")
        selected = {direct}
        for name, p in data["plans"].items():
            clear, path, uses, worst, *_ = p["trips"][i]
            if clear < 0:
                require(name == "none" and path == -1 and not uses and not worst, "missing")
                continue
            selected.add(path)
            require(d <= clear <= 2*d, "clear bound")
            if worst:
                e, j, walk, back, after, opt = worst
                require(0 <= 2*j < len(data["geo"][str(e)])-2, "missing position")
                require(d <= opt <= walk+back+after <= 2*opt, "closure bound")
                count += 1
        for path in selected:
            xy = data["xy"][str(s)]
            for chunk in data["paths"][path]:
                for edge in data["chunks"][chunk]:
                    line = data["geo"][str(edge)]
                    if line[:2] == xy:
                        xy = line[-2:]
                    else:
                        require(line[-2:] == xy, "geographic discontinuity")
                        xy = line[:2]
            require(xy == data["xy"][str(t)], "wrong endpoint")
    require(count == 20433, "closure count")
    print("Verified", count, "closure examples and all geographic joins")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path)
    verify(checked_bytes(p.parse_args().input.read_bytes()))
