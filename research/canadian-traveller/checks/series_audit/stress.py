"""Directed tests of the series-parallel policy, including rare positive-probability outcomes."""

from .reference import Audit, TOTAL, World, expression
from fractions import Fraction as F
from random import Random
from math import isqrt, ceil
import sys


def balanced(level, arity=2, stretch=1):
    if not level:
        return 'P', -1, stretch
    child = balanced(level - 1, arity, stretch)
    volume = arity**level if stretch == 1 else 1
    return 'P', -volume, ('S', *((child,) * arity))


class Controls:
    """Fix a legal outcome for positive-probability marks and gap coins."""

    def __init__(self, marks=(), stops=(), reverse=()):
        self.marks = set(marks)
        self.stops = set(stops)
        self.reverse = set(reverse)
        self.trial = 0
        self.order = 0

    def randrange(self, n):
        if not (n == 2):
            raise AssertionError('n==2')
        self.order += 1
        return int(self.order in self.reverse)

    def choose_bit(self, units, total, label):
        if not (0 <= units <= total):
            raise AssertionError('0<=units<=total')
        if label == 'gap':
            self.trial += 1
            desired = self.trial in self.stops
        else:
            desired = self.trial in self.marks
        return units == total or desired and units > 0


def check(spec, T, Q, N=2, L=1, mode=0, marks=(), stops=(), alpha=None):
    w = World()
    n = expression(w, w.vertex(), w.vertex(), spec)
    a = Audit(n, Controls(marks, stops), Q, N, L, F(1, 2), mode, T, alpha=alpha)
    return a, a.finish()


def case_activation():
    n = ('S', 75, ('P', -25, -25, -25, -26, -26, 27))
    run, ok = check(n, 200, 2)
    if not (ok and run.m == 100 and run.D == 102):
        raise AssertionError('ok and run.m==100 and run.D==102')
    if not (run.V == 1 and len(run.failures) == 5 and run.cheap == 3):
        raise AssertionError('run.V==1 and len(run.failures)==5 and run.cheap==3')
    if not (run.exits['delayed activation'] == 1):
        raise AssertionError("run.exits['delayed activation']==1")
    print('quota strict boundary', 'rated', 2, 'not rated', run.cheap, 'failed', len(run.failures))


def case_stopping():
    run, ok = check(('S', 1000, ('P', -900, 901)), 2000, 2, stops=[1])
    if not (ok and run.exits['nonhigh stops'] == 1 and run.total == 3901):
        raise AssertionError("ok and run.exits['nonhigh stops']==1 and run.total==3901")
    print('nonhigh stop', 'travel', run.total, 'unit probability', run.gap_weight(1), '/', run.M)
    # Each increment has stopping probability strictly between 0 and 1.
    # Force every such coin to continue, reaching the exceptional overflow.
    stream = ('P', *(-k for k in range(100, 1101, 10)), 1110)
    run, ok = check(('S', 1000, stream), 2000, 200)
    if not (not ok and run.overflows == 1 and len(run.failures) == 101):
        raise AssertionError('not ok and run.overflows==1 and len(run.failures)==101')
    p = F(run.gap_weight(10), run.M)
    if not ((1 - p) ** 101 < F(1, 2 ** (8 * run.ell))):
        raise AssertionError('(1-p)**101 < F(1,2**(8*run.ell))')
    print(
        'forced overflow', 'draws', len(run.failures), 'p', p, 'probability', float((1 - p) ** 101)
    )


def case_fractional():
    link = ('P', -1000, -1012, -1028, 20000)
    spec = ('P', ('S', ('P', 8000, -1000, 2000), link), 15000)
    r, ok = check(spec, 15000, 4, L=100, marks=[1])
    if not (ok and r.exits['potential premiums'] == 3):
        raise AssertionError("ok and r.exits['potential premiums']==3")
    if not (r.exits['nonsaturated premium probabilities'] == 2):
        raise AssertionError("r.exits['nonsaturated premium probabilities']==2")
    if not (r.potential_weight == r.M + r.gap_weight(12) + r.gap_weight(16)):
        raise AssertionError('r.potential_weight==r.M+r.gap_weight(12)+r.gap_weight(16)')
    print('fractional premium event weight', F(r.potential_weight, r.M))
    # No stochastic marker. A saturated prefix cuts before the entire cheaper subtree.
    lower = ('S', ('P', -1, -1, 1), ('P', 3000, 2000))
    spec = ('P', -1, ('S', ('P', 8000, lower), link), 15000)
    r, ok = check(spec, 15000, 2, L=100)
    if not (ok and not r.U and r.exits['activation before chosen'] >= 1):
        raise AssertionError("ok and not r.U and r.exits['activation before chosen']>=1")
    if not (r.exits['nonsaturated premium probabilities'] >= 1):
        raise AssertionError("r.exits['nonsaturated premium probabilities']>=1")
    print('deterministic cuts only', 'fractional premium weight', F(r.potential_weight, r.M))


def rank(m, depth, mode, small_weight):
    def arm(i):
        return 10 * m + 2 * (m - i)

    tree = ('P', arm(m), -1, 5 * m)
    for i in reversed(range(1, m)):
        tree = ('P', arm(i), ('S', tree, -1), 5 * m)
    spec = ('P', ('S', tree, -1), 18 * m)
    for j in range(depth):
        spec = ('S', ('P', -1, -1, 1), spec, 1)
    spec = ('P', -1, spec)
    T = 20 * m + 3 * depth
    r, ok = check(
        spec, T, 2, L=T, mode=mode, marks=[2 * depth + 2], alpha=2 if small_weight else None
    )
    if not (ok and r.inner == depth and r.U == 1):
        raise AssertionError('ok and r.inner==depth and r.U==1')
    if not (r.exits['potential premiums'] == m):
        raise AssertionError("r.exits['potential premiums']==m")
    if depth:
        if not (r.exits['premium inside inner'] == m):
            raise AssertionError("r.exits['premium inside inner']==m")
    if small_weight:
        if not (r.exits['weighted separated comparisons'] > 0):
            raise AssertionError("r.exits['weighted separated comparisons']>0")
    print(
        'rank',
        'overlap',
        m,
        'depth',
        depth,
        'a',
        r.alpha,
        'separated',
        r.exits['weighted separated comparisons'],
        flush=True,
    )


def nested(depth, mode):
    tree = ('P', -10, 10)
    for j in range(depth):
        tree = ('S', ('P', -1, 2), tree, ('P', -1, 2))
    r, ok = check(('P', -1, tree), 4 * depth + 10, 1, mode=mode)
    if not (ok and r.inner == depth and r.exits['inner success'] == depth):
        raise AssertionError("ok and r.inner==depth and r.exits['inner success']==depth")
    if not (len(r.critical_links) == 2 * depth):
        raise AssertionError('len(r.critical_links)==2*depth')
    print(
        'nested',
        'depth',
        depth,
        'layout',
        mode,
        'calls',
        r.macro,
        'inner',
        r.inner,
        'in-pass',
        r.exits['in-pass activation'],
    )


def laminar(height, arity, stretch):
    n = arity**height
    spec = ('P', -1, balanced(height, arity, stretch))
    r, ok = check(spec, n * stretch, 1)
    links = r.critical_links
    b = sum(link.born for link in links)
    gap = sum(sum(v for g, v in link.slots[: link.count]) for link in links)
    if not (ok and len(links) == n - 1):
        raise AssertionError('ok and len(links)==n-1')
    if stretch == 1:
        if not (b == height * (arity - 1) * arity ** (height - 1)):
            raise AssertionError('b==height*(arity-1)*arity**(height-1)')
        if not (gap == 0):
            raise AssertionError('gap==0')
    else:
        if not (gap > r.D * (arity - 1) / arity - 2 * n):
            raise AssertionError('gap>r.D*(arity-1)/arity-2*n')
    print(
        'laminar',
        'height',
        height,
        'arity',
        arity,
        'D',
        r.D,
        'sum b',
        b,
        'sum gaps',
        gap,
        'selected',
        len(links),
        'actual cheap local charges',
        r.cheap,
    )


def returns():
    over = ('P', -1, ('S', 20, ('P', -1, -1, 1), ('P', -1, 33), 14, 1))
    run, ok = check(over, 38, 2)
    if not (not ok and run.exits['retirements'] == 1):
        raise AssertionError("not ok and run.exits['retirements']==1")
    fixed = ('P', -1, ('S', 20, ('P', -1, -1, 1), ('P', -1, 33), ('P', -1, -1, 1), 14, 1))
    run, ok = check(fixed, 38, 2)
    if not (ok and not run.cover and run.exits['positive reset'] == 1):
        raise AssertionError("ok and not run.cover and run.exits['positive reset']==1")
    after = ('P', -1, 40, ('S', ('P', -1, -1, 50), ('P', 20, 12)))
    run, ok = check(after, 45, 1, L=45)
    if not (ok and run.cover and run.V == 2 and run.inner == 0 and run.macro == 1):
        raise AssertionError('ok and run.cover and run.V==2 and run.inner==0 and run.macro==1')
    if not (run.root.actual.cuts == {0, 2} and run.after == 1):
        raise AssertionError('run.root.actual.cuts=={0,2} and run.after==1')
    before = ('P', -1, ('S', ('P', -1, -1, 2), ('P', -10, 100)), 55)
    run, ok = check(before, 60, 1, L=60)
    if not (ok and run.inner == 1 and run.exits['inherited comparison'] >= 2):
        raise AssertionError("ok and run.inner==1 and run.exits['inherited comparison']>=2")
    if not (run.exits['inner exhaustion'] == 1):
        raise AssertionError("run.exits['inner exhaustion']==1")
    print('retirement, positive reset, cut, inherited sibling comparisons passed')


def production(mode):
    # Real N>=2 and an honest public budget below the physical edge count.
    K = 2704
    ell = (2 * K - 1).bit_length()
    N = isqrt(isqrt(K // (ell * ell)))
    if not (N >= 2 and N**4 * ell**2 <= K < (N + 1) ** 4 * ell**2):
        raise AssertionError('N>=2 and N**4*ell**2<=K<(N+1)**4*ell**2')
    Q = ceil(F(K, N))
    b = F(1, 1 << (ceil(F(K, N * N)) - 1).bit_length())
    if not (F(N * N, 2 * K) < b <= F(N * N, K)):
        raise AssertionError('F(N*N,2*K)<b<=F(N*N,K)')
    repeated = ('P', *(('S', 1, -1) for i in range(Q)), 2)
    other = ('P', -3, 3)
    spec = ('S', repeated, other) if mode == 0 else ('S', other, repeated)
    w = World()
    n = expression(w, w.vertex(), w.vertex(), spec)
    rng = Random(52931 + mode)
    m = n.shortest(w.known)[0]
    M = 1 << ((K**4 - 1).bit_length())
    T = F(m * M, rng.getrandbits(M.bit_length() - 1) + 1)
    r = Audit(n, rng, Q, N, N, b, mode, T, k=K - 1)
    ok = r.finish()
    if not (ok and r.V == 1 and r.cover and r.m == 5 and r.D == 5):
        raise AssertionError('ok and r.V==1 and r.cover and r.m==5 and r.D==5')
    if len(r.failures) not in (Q, Q + 1):
        raise AssertionError('len(r.failures) in (Q,Q+1)')
    print(
        'actual parameters',
        'layout',
        mode,
        'K',
        K,
        'N',
        N,
        'Q',
        Q,
        'b',
        b,
        'a',
        r.alpha,
        'T',
        T,
        'edges',
        len(w.road),
        'failures',
        len(r.failures),
        'travel',
        r.total,
        flush=True,
    )


if __name__ == '__main__':
    sys.setrecursionlimit(5000)
    if len(sys.argv) > 1:
        production(int(sys.argv[1]))
    else:
        case_activation()
        case_stopping()
        case_fractional()
        returns()
        for mode in [0, 1]:
            nested(50, mode)
        for args in [(7, 2, 1), (4, 4, 1), (6, 2, 1000)]:
            laminar(*args)
        for reduce in (False, True):
            rank(160, 0, 0, reduce)
            rank(160, 5, 1, reduce)
    print('totals', dict(sorted(TOTAL.items())), flush=True)
