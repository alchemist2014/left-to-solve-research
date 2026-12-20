"""Reconstruct the planning comparison from the browser's numeric payload."""
from fractions import Fraction
from itertools import combinations
from experiments.shared_audit.verify import INDEX_SHA, require
from .expand import decode_priority, ints


MINIMUM = [188, 156, 132, 112, 92, 76, 64, 53, 42, 35, 29, 25, 21,
           17, 14, 12, 10, 8, 7, 6, 5, 4, 3, 2, 1, 0]
PREFIX_COUNTS = {
    "additive": [191, 158, 134, 115, 95, 76, 64, 53, 43, 36, 30, 26, 22, 18],
    "ratio": [197, 162, 138, 117, 95, 77, 65, 54, 42, 35, 29, 25, 21, 17],
}
EXTRA_SEGMENTS = {9308: 2, 13036: 2, 14317: 3, 15983: 3, 27719: 2, 64845: 8, 67951: 2,
                  75358: 8, 75359: 10, 86405: 1, 86418: 9, 89905: 2, 89906: 4, 93474: 3}
RATIO = Fraction(7068477, 5073035)
TOTAL = 29925203063


def selection(entries, items):
    require(type(entries) is list and ints(entries, len(entries))
            and len(entries) == len(set(entries))
            and all(0 <= i < len(items) for i in entries), "invalid list")
    return [items[i] for i in entries]


def geography(base, study):
    items = study["intervals"]
    extra = study["extraGeo"]
    require(len(items) == 354 and all(ints(r, 4) for r in items) and
            len({tuple(r[:3]) for r in items}) == 354, "bad intervals")
    chains = {str(row[0]) for row in items}
    require(len(chains) == 223 and type(extra) is dict and len(extra) == 14
            and extra.keys() == chains - base["geo"].keys(), "extra chain keys")
    for chain, n in EXTRA_SEGMENTS.items():
        line = extra[str(chain)]
        require(ints(line, 2*n + 2) and all(0 <= x <= 200000 for x in line[::2])
                and all(0 <= y <= 80000 for y in line[1::2]), "projection bounds")
    geo = base["geo"] | extra
    for e, i, n, cm in items:
        line = geo[str(e)]
        require(0 <= e < 94259 and 0 <= i < i+n < len(line)//2
                and len(line) % 2 == 0 and ints(line, len(line))
                and cm >= n and (n == 1 or cm <= 25000), "bad physical span")
    return items


def verify_order(order, items, start):
    separate = order["independent"]
    require([len(x) for x in separate] == MINIMUM, "independent plan lengths")
    selected = [selection(plan, items) for plan in separate]
    require(selected[0] == start["reports"], "different initial list")
    positions = [(e, j) for e, i, n, _ in selected[5] for j in range(i, i+n)]
    require((len(set(positions)), len(positions)) == (250, 264), "overlap accounting")
    for name, excess, factor in [("additive", 3, [18, 17]), ("ratio", 9, [197, 188])]:
        result = order[name]
        counts = result["counts"]
        full = selection(result["full"], items)
        require(ints(counts, len(MINIMUM)) and counts == sorted(counts, reverse=True)
                and len(full) == counts[0] and counts == PREFIX_COUNTS[name] + MINIMUM[14:], "not nested")
        gaps = [n-k for n, k in zip(counts, MINIMUM, strict=True)]
        worst = max(Fraction(n, k) for n, k in zip(counts, MINIMUM, strict=True) if k)
        require(ints(result["factor"], 2) and type(result["maximum_extra"]) is int,
                "order metric types")
        require(min(gaps) == 0 and max(gaps) == result["maximum_extra"] == excess
                and result["factor"] == factor and worst == Fraction(*factor), "order regrets")


def verify_additions(upgrade, items, original, direct, start):
    final, first = {}, {}
    for name, (saving, hits) in [("singles", (580836671, 2059)), ("pairs", (914696481, 1793))]:
        path = range(26) if name == "singles" else [*range(0, 25, 2), 25]
        costs = original.copy()
        purchased = []
        for k, step in zip(path, upgrade[name], strict=True):
            require(ints([step["k"], step["totalCm"], step["stepHits"], step["improved"]], 4),
                    "purchase metric types")
            purchased.extend(step["added"])
            require(k == len(purchased) == step["k"], "wrong number of purchases")
            selection(start + purchased, items)
            changed = set()
            for row in step["changes"]:
                require(ints(row, 2), "invalid change record")
                i, gain = row
                require(0 <= i < len(costs) and i not in changed and gain > 0, "change index")
                costs[i] -= gain
                require(costs[i] >= direct[i], "saved too much")
                changed.add(i)
            improved = sum(x < y for x, y in zip(costs, original, strict=True))
            require(len(changed) == step["stepHits"] and improved == step["improved"]
                    and sum(costs) == step["totalCm"] and bool(k) == bool(changed),
                    "different step or cumulative results")
            if k == 2:
                first[name] = set(purchased), costs.copy()
                require((TOTAL-sum(costs), improved) == (165904384, 724), "first pair")
        require((TOTAL-sum(costs), improved) == (saving, hits), "last purchase")
        final[name] = costs
    require(first["singles"] == first["pairs"], "inconsistent first pair")
    diff = [a-b for a, b in zip(final["singles"], final["pairs"], strict=True)]
    require(sum(d > 0 for d in diff) == 1164 and diff.count(0) == 1768, "head-to-head")
    joint = upgrade["example"]
    require([r[:3] for r in selection(joint["added"], items)] ==
            [[75359, 0, 6], [75359, 6, 4]] and joint["alone"] == [0, 0]
            and joint["gain"] == 136437054 and joint["hits"] == 399, "joint example")


def verify_detail(detail, direct, original):
    expected = {"total": (27838239540, Fraction(2235, 1148), 0, 0),
                "worst": (27846896665, RATIO, 166, 717095),
                "limited": (27847837834, RATIO, 412, 51813)}
    require(set(detail) == set(expected), "allocation fields")
    for key, (target, roof, longer, longest) in expected.items():
        rows = detail[key]
        require(len(rows) == len(direct) and all(ints(row, 2) for row in rows),
                "allocation shape")
        ratios = []
        for (q, w), d, before in zip(rows, direct, original, strict=True):
            require(0 <= q <= 20 and d <= w <= before <= 2*d and ((q == 0) == (w == before)),
                    "invalid additional allowance")
            ratios.append(Fraction(w, d))
        variation = [v[1]-ref[1] for v, ref in zip(rows, detail["total"], strict=True)]
        require(sum(q for q, _ in rows) == 18300 and sum(w for _, w in rows) == target
                and max(ratios) == roof and max(variation) == longest
                and sum(x > 0 for x in variation) == longer
                and sum(x < 0 for x in variation) == (99 if longer else 0),
                "priority change")
    for first, second in combinations(detail.values(), 2):
        for (a, v), (b, w) in zip(first, second, strict=True):
            require((a > b) - (a < b) == (w > v) - (w < v), "inconsistent trip curve")


def verify_budget(series, direct):
    rows = decode_priority(series)
    require(len(rows) == 61920 and rows[0] == [0, TOTAL, 101167, 51488, TOTAL, 0]
            and len(series["roof"]) == 3102 and rows[-1][1] == 27176652770 >= direct, "priority endpoints")
    require(rows[18300][1:] == [27838239540, 7068477, 5073035, 27846896665, 8657125]
            and rows[3285][2:4] == rows[-1][2:4] == [7068477, 5073035]
            and rows[3284][2:4] != rows[-1][2:4], "priority samples")
    require(all(b[4] <= a[4] or b[2]*a[3] < b[3]*a[2] for a, b in zip(rows, rows[1:])),
            "unexplained rise")
    rises = [(b[4]-a[4], b[0]) for a, b in zip(rows, rows[1:]) if b[4] > a[4]]
    require(len(rises) == 123 and max(rises) == (6612941, 639), "rise count")
    require(max((r[5], r[0]) for r in rows) == (570367441, 3277)
            and min(r[0] for r in rows[1:] if not r[5]) == 46318
            and max(r[0] for r in rows if r[5]) == 46327 and rows[46327][5] == 2,
            "premium extrema")


def verify_study(base, study):
    """Numerical checks, separate from byte authentication and original proofs."""
    try:
        require(type(study["version"]) is int and study["version"] == 1 and
                study["index"] == INDEX_SHA, "unknown study")
        items = geography(base, study)
        start = base["plans"]["250m"]
        original = [r[0] for r in start["trips"]]
        direct = [b[2] for b in base["base"]]
        require(len(original) == len(direct) == 3660 and sum(original) == TOTAL
                and sum(direct) == 25060707947, "reference panel")
        verify_order(study["order"], items, start)
        verify_additions(study["upgrade"], items, original, direct,
                         study["order"]["independent"][0])
        verify_detail(study["allocation"]["detail"], direct, original)
        verify_budget(study["allocation"]["priority"], sum(direct))
    except (TypeError, KeyError, IndexError) as error:
        raise ValueError("wrong comparison shape") from error
