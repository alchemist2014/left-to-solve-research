"""Independent certificate by enumerating local batch labels.

Every vertex of a small component can be checked in any one batch or
skipped. We do not use the solver's postponement or reverse selection.
"""

from itertools import product
from experiments.shared_audit.reference import require
from .limits import components, lower, react


def _profiles(w, h, block, r):
    require(len(block) <= 10, "component exceeds finite audit domain")
    # 0 = untouched. Positive numbers are simultaneous query batches.
    records = set()
    for labels in product(range(r + 1), repeat=len(block)):
        tag = dict(zip(block, labels, strict=True))
        if any(not tag[v] and any(tag[x] in (0, r) for x in h[v]) for v in block):
            continue
        prefix = [0] * r
        excess = [0] * r
        for v, i in tag.items():
            if not i:
                continue
            prefix[i - 1] += w[v]
            rem = sum(w[x] for x in h[v] if not tag[x] or tag[x] > i)
            excess[i - 1] = max(excess[i - 1], rem)
        require(not excess[-1], "last round needs more checks")
        records.add(
            (sum(prefix), prefix[0], excess[0], prefix[0] + prefix[1] if r == 3 else 0, excess[1])
        )
    minimum = min(z[0] for z in records)
    return minimum, sorted((c - minimum, a, b, d, e) for c, a, b, d, e in records)


def _exclude(w, forced, doubles, r, probe):
    """Test if even the unforced subproblem rules out a smaller bill."""
    require(r in (2, 3), "label proof only for two or three batches")
    h = {}
    for a, b in doubles:
        if a not in forced and b not in forced:
            h.setdefault(a, set()).add(b)
            h.setdefault(b, set()).add(a)
    budget = probe - sum(w[e] for e in forced)
    groups = list(components(h))
    data = [_profiles(w, h, block, r) for block in groups]
    allowance = budget - sum(minimum for minimum, _ in data)
    rows = [[(d, a, m, b, n) for d, a, m, b, n in records if d <= allowance] for _, records in data]
    # The sum of prefixes across components is additive. The largest
    # followup, in contrast, is one component maximum.
    maxima = {0} | {row[-1] for options in rows for row in options}
    transitions = 0
    for cap in sorted(maxima):
        table = {(0, 0, 0): 0}
        for options in rows:
            next_table = {}
            for d, a, m, b, n in options:
                if n > cap:
                    continue
                for (loss, p, h1), cost in table.items():
                    transitions += 1
                    index = (loss + d, p + b, max(h1, m))
                    if index[0] > allowance or index[1] + cap > budget:
                        continue
                    price = a + cost
                    if price + index[2] <= budget and price < next_table.get(index, budget + 1):
                        next_table[index] = price
            table = next_table
            if not table:
                break
        require(not table, "smaller price not excluded")
    return dict(
        excluded=probe,
        labelings=sum((r + 1) ** len(c) for c in groups),
        profiles=sum(len(z) for _, z in data),
        thresholds=len(maxima),
        transitions=transitions,
    )


def verify(weights, singles, doubles, batches, claimed):
    """Reject missing coverage, late questions and under-supported optima."""
    require(isinstance(batches, (list, tuple)) and 1 <= len(batches) <= 4, "invalid batch count")
    responses = react(weights, singles, doubles)
    left = set(weights)
    clear = 0
    sizes = []
    worst = []
    for i, batch in enumerate(batches):
        require(isinstance(batch, (list, tuple)), "missing batch")
        used = 0
        for e in batch:
            require(type(e) is int and e in left, "unavailable chain")
            left.remove(e)
            used += weights[e]
        sizes.append(used)
        clear += used
        extra = max((sum(weights[x] for x in left if x in responses[e]) for e in batch), default=0)
        worst.append(clear + extra)
        require(i + 1 < len(batches) or not extra, "no time to resolve negative answer")
    require(
        left.isdisjoint(singles) and all(left.isdisjoint(responses[e]) for e in left),
        "unresolved clear case",
    )
    require(type(claimed) is int and max(worst) == claimed, "bad price")
    result = dict(checked=claimed, sizes=sizes, clear=clear, branch_bounds=worst)
    if len(batches) == 1:
        active = set(singles)
        for e, f in doubles:
            active.update((e, f))
        require(claimed == sum(weights[e] for e in active), "not minimum fixed list")
        return dict(**result, mode="fixed")
    bound = lower(weights, singles, doubles)["lower"]
    require(bound <= claimed, "lower bound exceeded")
    if bound == claimed:
        return dict(**result, mode="last question")
    details = _exclude(weights, set(singles), doubles, len(batches), claimed - 1)
    return dict(**result, mode="local labelings", **details)
