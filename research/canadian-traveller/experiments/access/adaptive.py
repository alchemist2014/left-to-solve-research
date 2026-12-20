"""Exact centralized question schedules when at most two segments can fail.

The input has a price per chain and a bit set of ordered trips for each
minimal cut. The result is a worst-case price and the clear order. When a
chain first reports a closure, use the remaining tests from followups().
The graph optimization can be exponential. Small components help.
"""

from functools import cache

from experiments.shared_audit.reference import require
from .model import affected


def followups(weights, singles, doubles):
    """Outstanding chains to cover after the first disabled chain e.

    A second closure matters only when it adds a trip loss. It can do this
    either on its own or by forming a minimal pair with e.
    """
    needed = affected(singles, doubles)
    require(
        isinstance(weights, dict)
        and all(type(e) is int and e >= 0 and type(w) is int and w > 0 for e, w in weights.items()),
        "invalid query costs",
    )
    require(needed.keys() <= weights.keys(), "unknown chain")
    responses = {
        e: {f for f, mask in singles.items() if mask & ~singles.get(e, 0)} for e in weights
    }
    for e, f in doubles:
        responses[e].add(f)
        responses[f].add(e)
    return responses


def score(weights, singles, doubles, order):
    """Worst cost, including a first negative on a block's last report."""
    after = followups(weights, singles, doubles)
    checked = set()
    prefix = worst = 0
    for e in order:
        require(type(e) is int and e in weights and e not in checked, "invalid check order")
        checked.add(e)
        prefix += weights[e]
        worst = max(worst, prefix + sum(weights[f] for f in after[e] - checked))
    require(
        singles.keys() <= checked and all(e in checked or f in checked for e, f in doubles),
        "insufficient on clear roads",
    )
    return worst


def _weigh(weights, vertices):
    return sum(weights[v] for v in vertices)


def _schedule(weights, selected, after):
    """Choose the last remaining question minimizing its own branch cost.

    Removing this chain reduces every other candidate's cost or leaves it
    unchanged. Any feasible order can move the chosen chain to this position.
    """
    left = set(selected)
    prefix = worst = _weigh(weights, left)
    reverse = []
    while left:
        extra, e = min((_weigh(weights, after[x] - left), x) for x in left)
        worst = max(worst, prefix + extra)
        reverse.append(e)
        left.remove(e)
        prefix -= weights[e]
    return worst, reverse[::-1]


def _component(vertices, graph):
    stack = [min(vertices)]
    result = set(stack)
    while stack:
        v = stack.pop()
        more = (graph[v] & vertices) - result
        stack.extend(more)
        result.update(more)
    return frozenset(result)


def _last_steps(weights, graph):
    """Upper bound on possible savings and independent sets attaining it.

    At the last checked vertex v the unqueried non-neighbours of v form
    an independent set outside the closed neighbourhood of v. Maximize
    that weight by recursion within components.
    """

    @cache
    def best(part):
        if not part:
            return 0, ()
        block = _component(part, graph)
        if part != block:
            a, left = best(block)
            b, right = best(part - block)
            return a + b, left + right
        v = max(part, key=lambda i: (len(graph[i] & part), -i))
        rest = part - {v}
        removed = best(rest)
        cost, tail = best(rest - graph[v])
        return max(removed, (cost + weights[v], (v,) + tail))

    vertices = frozenset(graph)
    support = [(best(vertices - {v} - graph[v]), v) for v in sorted(vertices)]
    upper = max(cost for (cost, _), _ in support)
    seeds = []
    for (cost, choices), v in support:
        if cost != upper:
            continue
        # Optional extension on neighbours of v. It preserves the bound.
        independent = set(choices)
        for u in sorted(graph[v], key=lambda x: (-weights[x], x)):
            if graph[u].isdisjoint(independent):
                independent.add(u)
        seeds.append(frozenset(independent))
    return upper, list(dict.fromkeys(seeds))


def _maximal(graph):
    """Iterative maximal independent set enumeration if the bound is loose.

    A maximal extension of a skipped independent set can only remove
    unnecessary tests. Bron-Kerbosch on the complement avoids duplicates.
    """
    universe = set(graph)
    friends = {e: universe - graph[e] - {e} for e in graph}
    stack = [(set(), universe, set())]
    while stack:
        chosen, todo, done = stack.pop()
        if not todo and not done:
            yield chosen
            continue
        pivot = max(todo | done, key=lambda v: (len(todo & friends[v]), -v))
        for v in sorted(todo - friends[pivot]):
            stack.append((chosen | {v}, todo & friends[v], done & friends[v]))
            todo.remove(v)
            done.add(v)


def _optional(weights, graph, floor):
    if not graph:
        return 0, []
    universe = set(graph)
    total = _weigh(weights, universe)
    saved, seeds = _last_steps(weights, graph)
    lower = max(floor, total - saved)
    record = (total, sorted(universe))
    for choices in (seeds, _maximal(graph)):
        for skipped in choices:
            if total - _weigh(weights, skipped) < record[0]:
                record = min(record, _schedule(weights, universe - skipped, graph))
            if record[0] <= lower:
                return record
    return record


def solve(weights, singles, doubles):
    """Match a necessary and sufficient worst price to a clear order."""
    after = followups(weights, singles, doubles)
    forced = set(singles)
    price, first = _schedule(weights, forced, after)
    paid = _weigh(weights, forced)
    # All forced vertices may precede the others. Each is needed anyway
    # after any unforced failure. Other vertices with no edges left drop out.
    graph = {e: after[e] - forced for e in after if e not in forced and after[e] - forced}
    rest, last = _optional(weights, graph, price - paid)
    value = max(price, paid + rest)
    order = first + last
    require(score(weights, singles, doubles, order) == value, "inconsistent optimal schedule")
    return value, order
