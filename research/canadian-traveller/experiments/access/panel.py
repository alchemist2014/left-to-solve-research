"""Read a frozen road index and exchange trip losses with two cut enumerators."""

from collections import defaultdict
from itertools import permutations
from io import StringIO
from pathlib import Path

from experiments.shared_audit.recount import _roads, _target
from experiments.shared_audit.reference import inputs, require
from experiments.shared_audit.verify import validate_index

MAX = 10_000_000


def pairs(sites):
    return list(permutations(sorted(sites), 2))


def bits(mask):
    """Iterate set bits as zero-based indices."""
    require(type(mask) is int and mask >= 0, "invalid mask")
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask -= low


def load(index, export):
    """Pin both raw files and the path catalogue before reading single failures."""
    index, export = Path(index), Path(export)
    info = validate_index(index.parent, inputs(export))
    require(index.name == "index.txt", "unexpected index name")
    with index.open(encoding="ascii") as stream:
        n, sites, roads = _roads(stream)
        require(n == 61067 and len(roads) == 94259, "unexpected geometry")
        require(sum(len(q) for _, _, q in roads) == 572680, "unexpected chain lengths")
        require(list(sites) == info["sites"], "site order")
        bit = {pair: 1 << k for k, pair in enumerate(pairs(sites))}
        single = defaultdict(int)
        for t in sites:
            _, changes = _target(stream, n, sites, t)
            require(set(changes) == set(sites) - {t}, "missing pair")
            for s, charges in changes.items():
                for e, value in charges.items():
                    if value == -1:
                        single[e] |= bit[s, t]
        require(not stream.read().strip(), "surplus data")
    return n, roads, sites, dict(single)


def encode(n, roads, sites, singles):
    """Build the compact unweighted input. Zero-mask chains keep their IDs."""

    def valid(x):
        return type(x) is int and 0 <= x < n

    require(type(n) is int and 2 <= n <= MAX and 1 <= len(roads) <= MAX, "invalid size")
    require(2 <= len(sites) <= 64 and len(set(sites.values())) == len(sites), "site count")
    out = StringIO()
    print(n, len(roads), len(sites), file=out)
    for key, v in sorted(sites.items()):
        require(type(key) is int and 0 <= key < 2**31 and valid(v), "invalid site")
        print(key, v, file=out)
    seen = set()
    for u, v, positions in roads:
        require(valid(u) and valid(v) and u != v and positions, "invalid chain")
        mask = 3
        for raw, cm, permission in positions:
            require(type(raw) is int and raw >= 0 and raw not in seen, "invalid raw position")
            require(type(cm) is int and cm > 0, "invalid length")
            require(type(permission) is int and 1 <= permission <= 3, "invalid direction")
            seen.add(raw)
            mask &= permission
        print(u, v, mask, file=out)
    pair_ids = pairs(sites)
    entries = [[] for _ in pair_ids]
    for e, mask in sorted(singles.items()):
        require(type(e) is int and 0 <= e < len(roads), "unknown chain")
        require(type(mask) is int and 0 < mask < 1 << len(pair_ids), "unknown trip")
        for i in bits(mask):
            entries[i].append(e)
    for pair, hints in zip(pair_ids, entries, strict=True):
        print(*pair, len(hints), *hints, file=out)
    return out.getvalue()


def decode(m, sites, table):
    """Require canonical integer rows including pairs with zero losses."""
    trips = pairs(sites)
    data = table.splitlines()
    require(len(data) == len(trips), "wrong loss panel size")
    a, b = defaultdict(int), defaultdict(int)
    for i, (trip, line) in enumerate(zip(trips, data, strict=True)):
        tokens = line.split()
        require(
            len(tokens) >= 4 and all(x.isascii() and x.isdecimal() for x in tokens),
            "invalid numeric fields",
        )
        s, t, p, q, *values = map(int, tokens)
        require((s, t) == trip and len(values) == p + 2 * q, "bad trip row")
        require(all(0 <= e < m for e in values), "unknown edge")
        losses = values[:p]
        lost = set(losses)
        require(losses == sorted(lost), "unordered single losses")
        for e in losses:
            a[e] |= 1 << i
        last = (-1, -1)
        for e, f in zip(values[p::2], values[p + 1 :: 2], strict=True):
            require(
                last < (e, f) and e < f and e not in lost and f not in lost,
                "unordered or nonminimal pair loss",
            )
            b[e, f] |= 1 << i
            last = e, f
    return dict(sorted(a.items())), dict(sorted(b.items()))


def rows(roads, sites, singles, doubles):
    """Count minimal chain and raw cuts. No frequency weighting."""
    trips = pairs(sites)
    table = [[0, 0, 0, 0] for _ in trips]
    for e, mask in singles.items():
        for i in bits(mask):
            table[i][0] += 1
            table[i][1] += len(roads[e][2])
    for (e, f), mask in doubles.items():
        width = len(roads[e][2]) * len(roads[f][2])
        for i in bits(mask):
            table[i][2] += 1
            table[i][3] += width
    return [(*pair, *record) for pair, record in zip(trips, table, strict=True)]
