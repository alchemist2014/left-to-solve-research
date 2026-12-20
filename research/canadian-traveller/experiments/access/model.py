"""Minimum fixed lists for predeparture reachability with up to two closures."""

from experiments.shared.model import min_cover
from experiments.shared_audit.reference import require

from .panel import bits, pairs


def affected(singles, doubles):
    """Map each relevant chain to every trip for which its status can matter."""

    def chain(e):
        return type(e) is int and e >= 0

    def mask(x):
        return type(x) is int and x > 0

    require(isinstance(singles, dict) and isinstance(doubles, dict), "expected label dictionaries")
    require(all(chain(i) and mask(value) for i, value in singles.items()), "invalid single loss")
    relevant = singles.copy()
    for pair, loss in doubles.items():
        require(type(pair) is tuple and len(pair) == 2 and mask(loss), "bad double loss")
        e, f = pair
        require(chain(e) and chain(f) and e < f, "unordered cut pair")
        require(not loss & (singles.get(e, 0) | singles.get(f, 0)), "nonminimal double loss")
        relevant[e] = relevant.get(e, 0) | loss
        relevant[f] = relevant.get(f, 0) | loss
    return relevant


def marks(roads, sites, singles, doubles, *, local=False):
    """Every listed position is pivotal in two otherwise identical worlds.

    With local information, omit an endpoint position only when every
    affected trip gets that position's status before moving. A singleton
    can be visible from opposite ends on different trips.
    """
    needed = {}
    trips = pairs(sites)
    for e, loss in sorted(affected(singles, doubles).items()):
        require(e < len(roads) and loss.bit_length() <= len(trips), "unknown chain or trip")
        u, v, steps = roads[e]
        n = len(steps)
        require(n > 0, "empty chain")
        marks = set(range(n))
        if local:
            starts = {sites[trips[i][0]] for i in bits(loss)}
            for j in {0, n - 1}:
                if all((j == 0 and x == u) or (j == n - 1 and x == v) for x in starts):
                    marks.remove(j)
        if marks:
            needed[e] = marks
    return needed


def reports(roads, marks, cap):
    """Return sorted intervals. Zero means individual, -1 or None unlimited."""
    require(cap is None or (type(cap) is int and cap >= -1), "invalid span rule")
    result = []
    for e, positions in marks.items():
        require(type(e) is int and 0 <= e < len(roads), "bad chain ID")
        lengths = [q[1] for q in roads[e][2]]
        require(lengths and all(type(cm) is int and cm > 0 for cm in lengths), "invalid length")
        ids = tuple(positions)
        require(all(type(j) is int and 0 <= j < len(lengths) for j in ids), "bad position")
        intervals = min_cover(lengths, ids, None if cap == -1 else cap)
        result.extend((e, i, n) for i, n in intervals)
    return sorted(result)
