"""Exact bounds for one origin/destination group on a fully counted acyclic network."""
from collections import defaultdict, deque
from graphlib import TopologicalSorter


def maximum_flow(arcs, entries, exits):
    """Edmonds-Karp with measured arc counts as capacities; returns the flow value."""
    source, sink = object(), object()
    residual = defaultdict(dict)

    def add(u, v, capacity):
        residual[u][v] = residual[u].get(v, 0) + capacity
        residual[v].setdefault(u, 0)

    for u, v, capacity in arcs:
        add(u, v, capacity)
    for u, capacity in entries.items():
        add(source, u, capacity)
    for v, capacity in exits.items():
        add(v, sink, capacity)
    total = 0
    while True:
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v, capacity in residual[u].items():
                if capacity and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            return total
        v = sink
        path = []
        while v is not source:
            u = parent[v]
            path.append((u, v))
            v = u
        amount = min(residual[u][v] for u, v in path)
        for u, v in path:
            residual[u][v] -= amount
            residual[v][u] += amount
        total += amount


def analyze(counts, origins, destinations, selected_origins, selected_destinations):
    """Return (minimum, maximum, vertices witnessing ambiguity). Nodes are hashable."""
    origins, destinations = set(origins), set(destinations)
    a, b = set(selected_origins), set(selected_destinations)
    if origins & destinations or not a <= origins or not b <= destinations:
        raise ValueError("use disjoint terminal sets and select from them")
    incoming, outgoing = defaultdict(int), defaultdict(int)
    after = defaultdict(list)
    order = TopologicalSorter()
    arcs = []
    for u, v, count in counts:
        if type(count) is not int or count < 0:
            raise ValueError("counts must be nonnegative integers")
        if not count:
            continue
        if u in destinations or v in origins:
            raise ValueError("boundary arcs have the wrong direction")
        arcs.append((u, v, count))
        outgoing[u] += count
        incoming[v] += count
        after[u].append(v)
        order.add(v, u)
    nodes = list(order.static_order())
    terminals = origins | destinations
    for v in nodes:
        if v not in terminals and incoming[v] != outgoing[v]:
            raise ValueError("internal counts violate flow conservation")
    before_mask = {v: (1 if v in a else 2) if v in origins else 0 for v in nodes}
    after_mask = {v: (1 if v in b else 2) if v in destinations else 0 for v in nodes}
    for u in nodes:
        for v in after[u]:
            before_mask[v] |= before_mask[u]
    for u in reversed(nodes):
        for v in after[u]:
            after_mask[u] |= after_mask[v]
    witnesses = [v for v in nodes if before_mask[v] == after_mask[v] == 3]
    entries = {v: outgoing[v] for v in a}
    upper = maximum_flow(arcs, entries, {v: incoming[v] for v in b})
    other = maximum_flow(arcs, entries, {v: incoming[v] for v in destinations - b})
    return sum(entries.values()) - other, upper, witnesses
