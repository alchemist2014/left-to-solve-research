"""Exact expectation of the bridge policy on finite small instances.

Every grid shift has mass 1/m. Every adaptive draw is expanded at the raw
fair-bit level, including unequal multiplicities from reducing modulo an option
count. Distances are integers and all frequency calculations are rational.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache

from ctp.bridge import BridgeTraveller, grid_bits, RATIO
from ctp.schedule import shift
from ctp.sim import World, audit

from .exhaustive import distances


# Strict lower bound on 1/(2 ln(4/3)), certified by a positive geometric
# bound on the remainder of 2 atanh(1/7). Use this slightly stronger check
# so that numerical rounding can never make an invalid upper bound pass.
z = F(1, 7)
log_upper = 2*(sum(z**i / i for i in range(1, 18, 2))
               + z**19 / (19*(1-z*z)))
SLOPE = 1/(2*log_upper)


def representative(cap):
    """The policy sees only floor(cap) and floor(j cap/4) for j=1,3."""
    return max(F(cap//1), F(4*(3*cap//4), 3))


@lru_cache(262144)
def first_scale(index, bits):
    return shift(index, bits, RATIO)


def _distances(d, opt):
    if type(d) is not int or type(opt) is not int or not 0 < d <= opt:
        raise ValueError("expected integer distances with 0 < initial <= optimum")


@lru_cache(1024, typed=True)
def profiles(bits, d, opt):
    """Count identical cap sequences by bisection, not by sampling.

    Shift factors are nondecreasing in J. Therefore each vector of floor
    thresholds, including the first covering index, has a contiguous preimage.
    """
    _distances(d,opt)

    def word(i):
        x = d*first_scale(i, bits)
        out = []
        while True:
            out.append(representative(x))
            if x >= opt:
                return tuple(out)
            x *= RATIO

    # Monotonicity follows from the multiplicative approximation and
    # (1+1/m^2)^(2m) < 4/3, true here for m>=16.
    if bits < 4:
        raise ValueError("profiles require m>=16")
    result = []
    start, m = 0, 1 << bits
    while start < m:
        w = word(start)
        lo, hi = start, m
        while hi-lo > 1:
            mid = (hi+lo)//2
            if word(mid) == w:
                lo = mid
            else:
                hi = mid
        result.append((w, hi-start))
        start = hi
    return tuple(result)


class _BranchTape:
    """Follow a bit prefix, then zeros, and save every unexplored alternative."""
    def __init__(self, fixed, todo):
        self.todo = todo
        self.fixed = fixed
        self.bits = 0
        self.used = []

    def getrandbits(self, width):
        i = len(self.used)
        if i < len(self.fixed):
            a = self.fixed[i]
            assert 0 <= a < (1 << width)
        else:
            for a in reversed(range(1, 1 << width)):
                self.todo.append(tuple(self.used) + (a,))
            a = 0
        self.bits += width
        self.used.append(a)
        return a


def phase_distribution(g, s, t, blocked, cap, opt, k, known=frozenset()):
    """Check every possible physical walk and return the exact transition list."""
    todo, leaves = [()], []
    while todo:
        draw = _BranchTape(todo.pop(), todo)
        w = World(g, s, t, blocked)
        tr = BridgeTraveller(g, s, t, w.attempt, k=k, bitsource=draw)
        tr.known.update(known)
        ok = tr.phase(cap)
        assert len(draw.used) >= len(draw.fixed)
        marks = [e for e, status in w.log if not status]
        assert not known.intersection(marks) and set(marks) <= blocked
        assert len(marks) == len(set(marks)) and tr.known == known.union(marks)
        assert ok == (w.position == t)
        if ok:
            assert audit(g, s, t, blocked, w.log) == w.length and opt <= w.length
        else:
            assert w.position == s and cap < opt
            # Append a zero-length logical endpoint by checking this closed walk
            # independently, without calling the policy's other-end method.
            pos, length = s, 0
            for e, opened in w.log:
                u, v, weight = g.edges[e]
                assert pos in (u,v) and pos != t and opened == (e not in blocked)
                if opened:
                    pos = u if pos == v else v
                    length += weight
            assert pos == s and length == w.length
            assert distances(g.n, g.edges, tr.known)[0][s][t] > cap
        assert w.length <= (2*len(marks) + int(ok))*cap
        leaves.append((F(1, 1 << draw.bits), ok, w.length, frozenset(tr.known)))
    assert sum(p for p, *_ in leaves) == 1
    if opt <= cap:
        mean = sum(p*c for p, _, c, _ in leaves)
        budget = (len(blocked) if k is None else k) - len(known)
        assert mean <= (1 + F(3*budget, 2))*cap
        if k is not None and cap <= F(4*opt,3):
            unused = sum(p*(k-len(found)) for p, _, _, found in leaves)
            assert mean <= opt + F(3*budget,2)*cap - unused*cap/4
    return tuple(leaves)


def expected(g, s, t, closed, d, opt, k):
    """Compute the end-to-end expectation, including all phase histories."""
    stats = Counter()
    if k is not None:
        k = min(k, len(g.edges))
        if k < len(closed):
            raise ValueError("blockage count exceeds the advertised bound")
    if s == t:
        return F(0), stats
    _distances(d,opt)
    if k == 0:
        leaves = phase_distribution(g, s, t, closed, d, opt, 0)
        assert len(leaves) == 1 and leaves[0][:3] == (1, True, opt)
        stats.update(phases=1, walks=1, zero_k=1)
        return F(opt), stats
    bits = grid_bits(g, k)
    tables = {}
    stats['grid_indices'] += 1 << bits
    numerator = F(0)
    for word, count in profiles(bits, d, opt):
        stats['profiles'] += 1
        live = {frozenset(): F(1)}
        for cap in word:
            following = defaultdict(F)
            for known, mass in live.items():
                if (known, cap) not in tables:
                    outcomes = phase_distribution(g, s, t, closed, cap, opt, k, known)
                    tables[known, cap] = outcomes
                    stats['phases'] += 1
                    stats['walks'] += len(outcomes)
                    stats['with_history'] += int(bool(known))
                    stats['early_successes'] += sum(ok and cap < opt for _,ok,_,_ in outcomes)
                    stats['exhaustions'] += sum(not ok for _,ok,_,_ in outcomes)
                for p, ok, cost, new in tables[known, cap]:
                    numerator += count*mass*p*cost
                    if not ok:
                        following[new] += mass*p
            live = following
            if not live:
                break
        assert not live
    value = numerator/(1 << bits)
    coefficient = (1 + SLOPE*k if k is not None else F(117, 100) + SLOPE*len(closed))
    assert opt <= value <= coefficient*opt, (g.edges, s, t, closed, opt, value)
    return value, stats
