"""Check a proposed schedule against a separate component-wise counting bound."""

from itertools import combinations
from experiments.shared_audit.reference import require


def components(adj):
    unseen = set(adj)
    while unseen:
        seen = {min(unseen)}
        while True:
            old = len(seen)
            seen.update(*(adj[v] for v in tuple(seen)))
            if len(seen) == old:
                break
        unseen.difference_update(seen)
        yield tuple(sorted(seen))


def subsets(block):
    for n in range(len(block) + 1):
        yield from combinations(block, n)


def lower(weights, singles, doubles):
    """Enumerate all independent sets, including all possible last vertices.

    Small terminal cuts leave tiny connected components here. No schedules
    and no solver data enter this lower bound. It need not be tight on a
    different network.
    """
    graph = {}
    for e, f in doubles:
        if e not in singles and f not in singles:
            graph.setdefault(e, set()).add(f)
            graph.setdefault(f, set()).add(e)
    forced = sum(weights[e] for e in singles)
    rest = sum(weights[e] for e in graph)
    total = 0
    count = 0
    widest = 0
    independent_sets = 0
    gaps = {}
    for block in components(graph):
        require(len(block) <= 20, "exhaustive last-vertex check needs small components")
        count += 1
        widest = max(widest, len(block))
        avoid = {v: 0 for v in block}
        best = 0
        for choice in subsets(block):
            if any(y in graph[x] for x, y in combinations(choice, 2)):
                continue
            independent_sets += 1
            amount = sum(weights[x] for x in choice)
            best = max(best, amount)
            for v in block:
                if v not in choice and graph[v].isdisjoint(choice):
                    avoid[v] = max(avoid[v], amount)
        total += best
        gaps.update({v: best - value for v, value in avoid.items()})
    saving = total - min(gaps.values(), default=0)
    return dict(
        forced=forced,
        active=rest,
        components=count,
        max_component=widest,
        independent_sets=independent_sets,
        independence_weight=total,
        saving_bound=saving,
        lower=forced + rest - saving,
    )


def react(weights, singles, doubles):
    """Compare actual classification labels for the one- and two-loss worlds."""
    require(
        all(type(e) is int and e >= 0 and type(w) is int and w >= 1 for e, w in weights.items()),
        "invalid weights",
    )
    require(
        all(
            type(e) is int and e in weights and type(q) is int and q > 0 for e, q in singles.items()
        ),
        "invalid singletons",
    )
    for pair, q in doubles.items():
        require(
            type(pair) is tuple
            and len(pair) == 2
            and all(type(e) is int and e in weights for e in pair),
            "unknown pair",
        )
        e, f = pair
        require(
            e < f and type(q) is int and q > 0 and q & (singles.get(e, 0) | singles.get(f, 0)) == 0,
            "invalid pair loss",
        )
    labels = {e: set() for e in weights}
    for e, f in combinations(sorted(weights), 2):
        a, b = singles.get(e, 0), singles.get(f, 0)
        both = a | b | doubles.get((e, f), 0)
        if both != a:
            labels[e].add(f)
        if both != b:
            labels[f].add(e)
    return labels


def verify(weights, singles, doubles, order, claimed):
    """Accept only a matched unconditional lower and feasible upper."""
    after = react(weights, singles, doubles)
    result = lower(weights, singles, doubles)
    untouched = set(weights)
    cost = sum(weights.values())
    branches = []
    for e in order:
        require(type(e) is int and e in untouched, "unknown or repeated check")
        untouched.remove(e)
        branches.append(cost - sum(weights[f] for f in untouched if f not in after[e]))
    require(
        untouched.isdisjoint(singles) and all(untouched.isdisjoint(after[e]) for e in untouched),
        "clear plan fails to identify trips",
    )
    clear = cost - sum(weights[e] for e in untouched)
    worst = max([clear] + branches)
    require(type(claimed) is int and worst == claimed == result["lower"], "unmatched bounds")
    return dict(**result, clear=clear, costs=branches, worst=worst)
