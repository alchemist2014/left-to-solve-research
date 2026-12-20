"""Optimal bounded-bit threshold for the crossing-arc estimate in paper/layers.tex.

The cap is in normalized potential units. Certificates and physical lengths
are in integer graph units, so divide by graph.scale for the original units.
"""
from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction
from itertools import accumulate

from .layered import LayeredTraveller, _word, corridor_ends, prepare


@dataclass(frozen=True)
class CorridorLaw:
    levels: tuple
    counts: tuple
    bits: int
    cap: Fraction

    def draw(self, bitsource):
        if not self.levels:
            return Fraction(1)
        word = _word(bitsource, self.bits) if self.bits else 0
        for level, n in zip(self.levels, self.counts):
            if word < n:
                return level
            word -= n
        raise AssertionError("missing threshold mass")


def _profile(dag):
    end = corridor_ends(dag)
    return [(dag.h[u], end[v]) for u in dag.order for _, v in dag.out[u] if dag.h[u]]


def _constraints(rows):
    # Later deadlines with no larger tail cannot be binding. Retain all
    # original rows separately for budget certificates.
    by_end = {}
    for x, d in rows:
        by_end[d] = max(x, by_end.get(d, 0))
    result = []
    for d, x in sorted(by_end.items()):
        if not result or x > result[-1][0]:
            result.append((x, d))
    return result


def _greedy(rows, limit, size):
    """Earliest necessary mass at each deadline, or None if impossible.

    limit = twice the unnormalized price limit times size. A size of None
    permits unrestricted rational masses. Otherwise use integer counts.
    """
    M = 1 if size is None else size
    counts = []
    total = 0
    early = early_credit = first = 0
    for x, d in rows:
        while first < len(counts) and rows[first][1] <= x:
            early += counts[first]
            early_credit += rows[first][1] * counts[first]
            first += 1
        credit = early_credit + (total - early) * x
        deficit = max(0, 2 * M * x - limit - credit)
        n = Fraction(deficit, x) if size is None else (deficit + x - 1) // x
        total += n
        if total > M:
            return None
        counts.append(n)
    if counts:
        counts[-1] += M - total
    return tuple(counts)


def _validate(bits):
    if bits is not None and (type(bits) is not int or bits < 0):
        raise ValueError("expected a nonnegative integer bit count")


def corridor_feasible(dag, b, *, bits=None):
    """Does a law meet charge b? Omit bits to allow rational probabilities."""
    _validate(bits)
    if type(b) not in (int, Fraction):
        raise ValueError("expected a rational cap")
    if b < 0:
        return False
    limit = 2 * dag.L * b
    size = None if bits is None else 1 << bits
    if size is not None:
        limit = int(limit * size)
    return _greedy(_constraints(_profile(dag)), limit, size) is not None


def corridor_thresholds(dag, *, bits=None):
    """Minimize the maximum per-arc estimate on the requested dyadic mesh."""
    _validate(bits)
    profile = _profile(dag)
    if not profile:
        return CorridorLaw((), (), 0, Fraction(0))
    if bits is None:
        bits = (16 * len({x for x, d in profile}) - 1).bit_length()
    size = 1 << bits
    rows = _constraints(profile)
    lo, hi = -1, 2 * size * rows[-1][0]
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if _greedy(rows, mid, size) is not None:
            hi = mid
        else:
            lo = mid
    counts = _greedy(rows, hi, size)
    levels = tuple(Fraction(d, dag.L) for _, d in rows)
    return CorridorLaw(levels, counts, bits, Fraction(hi, 2 * size * dag.L))


def certificate(dag, k, *, bits=None):
    """Sum the k largest actual per-ID prices, assuming the plan has a survivor."""
    if type(k) is not int or k < 0:
        raise ValueError("expected a nonnegative integer budget")
    law = corridor_thresholds(dag, bits=bits)
    M = 1 << law.bits
    points = [int(x * dag.L) for x in law.levels]
    mass = list(accumulate(law.counts, initial=0))
    credit = list(accumulate((x*n for x, n in zip(points, law.counts)), initial=0))

    def price(x, d):
        i, j = bisect_right(points, x), bisect_right(points, d)
        return 2 * M * x - credit[i] - (mass[j] - mass[i]) * x
    prices = sorted((price(x, d) for x, d in _profile(dag)), reverse=True)
    return dag.L + Fraction(sum(prices[:k]), M)


def navigate(graph, s, t, attempt, *, arcs=None, bits=None, bitsource=None, notes=None):
    """One explicit promised plan, or rebuild the shortest plan on exhaustion."""
    _validate(bits)
    tr = LayeredTraveller(graph, s, t, attempt, notes=notes, bitsource=bitsource)
    if s == t:
        return
    while True:
        dag = prepare(graph, s, t, arcs=arcs, known=tr.known)
        law = corridor_thresholds(dag, bits=bits)
        if tr.phase(dag, law.draw(tr.bits), corridors=True):
            return
        if arcs is not None:
            raise ValueError("no survivor in the supplied plan, promise failed")
