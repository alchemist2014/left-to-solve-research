"""Exact OD ranges for small time layers with counted occupancies and unknown turns."""
from collections import defaultdict
from od_bounds import analyze


def tables(rows, columns, allowed):
    """All nonnegative integer tables on the permitted support with these margins."""
    if sum(rows.values()) != sum(columns.values()):
        return
    edges = [(u, v) for u, v in allowed if rows[u] and columns[v]]
    remaining_rows = rows.copy()
    remaining_cols = columns.copy()
    last_row = {u: i for i, (u, v) in enumerate(edges)}
    last_col = {v: i for i, (u, v) in enumerate(edges)}
    chosen = []

    def fill(i):
        if i == len(edges):
            if not any(remaining_rows.values()) and not any(remaining_cols.values()):
                yield tuple(chosen)
            return
        u, v = edges[i]
        hi = min(remaining_rows[u], remaining_cols[v])
        lo = max(remaining_rows[u] if i == last_row[u] else 0,
                 remaining_cols[v] if i == last_col[v] else 0)
        for count in range(lo, hi + 1):
            remaining_rows[u] -= count
            remaining_cols[v] -= count
            if count:
                chosen.append((u, v, count))
            yield from fill(i + 1)
            if count:
                chosen.pop()
            remaining_rows[u] += count
            remaining_cols[v] += count

    yield from fill(0)


def occupancy_ranges(layers, moves, starts, ends, selected_origins, selected_destinations):
    """Layers are cell:occupancy dicts with distinct cell IDs. moves[i] lists legal
    pairs from layer i to i+1. starts and ends list (port, cell, count) triples.
    Return disjoint inclusive intervals, or [] if the observations are inconsistent.
    Zero-traffic ports may be declared with a zero-count boundary triple."""
    origin = lambda label: ('origin', label)
    dest = lambda label: ('destination', label)
    cell = lambda label: ('cell', label)
    if not layers or len(moves) != len(layers) - 1:
        raise ValueError("provide one move relation per successive pair of layers")
    counts = {v: k for layer in layers for v, k in layer.items()}
    if len(counts) != sum(map(len, layers)):
        raise ValueError("use a distinct cell ID for each location and time")
    starts, ends = list(starts), list(ends)
    for k in list(counts.values()) + [k for _, _, k in starts + ends]:
        if type(k) is not int or k < 0:
            raise ValueError("counts must be nonnegative integers")
    born, finished = defaultdict(int), defaultdict(int)
    boundary = []
    for port, v, k in starts:
        if v not in counts:
            raise ValueError("unknown entry cell")
        born[v] += k
        boundary.append((origin(port), cell(v), k))
    for port, v, k in ends:
        if v not in counts:
            raise ValueError("unknown exit cell")
        finished[v] += k
        boundary.append((cell(v), dest(port), k))
    if (any(born[v] > n or finished[v] > n for v, n in counts.items())
            or any(born[v] != n for v, n in layers[0].items())
            or any(finished[v] != n for v, n in layers[-1].items())):
        return []
    interfaces = []
    for layer, following, allowed in zip(layers, layers[1:], moves):
        allowed = tuple(dict.fromkeys(allowed))
        if any(u not in layer or v not in following for u, v in allowed):
            raise ValueError("moves must connect consecutive layers")
        interfaces.append(({v: n - finished[v] for v, n in layer.items()},
                           {v: n - born[v] for v, n in following.items()}, allowed))
    origins = {origin(s) for s, _, _ in starts}
    destinations = {dest(t) for t, _, _ in ends}
    a = {origin(s) for s in selected_origins}
    b = {dest(t) for t in selected_destinations}
    intervals = set()

    def extend(i, arcs):
        if i == len(interfaces):
            low, high, _ = analyze(arcs, origins, destinations, a, b)
            intervals.add((low, high))
            return
        for table in tables(*interfaces[i]):
            extend(i + 1, arcs + [(cell(u), cell(v), k) for u, v, k in table])

    extend(0, boundary)
    merged = []
    for low, high in sorted(intervals):
        if merged and low <= merged[-1][1] + 1:
            merged[-1] = (merged[-1][0], max(merged[-1][1], high))
        else:
            merged.append((low, high))
    return merged
