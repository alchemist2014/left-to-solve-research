"""Finite checks of the order inversion and Fourier grid inequalities. Python 3.9+."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from json import dumps
from math import isqrt, prod


def inverse(M):
    # Rows and columns start at the first possibly nonzero coordinate of M.
    n = len(M)
    g = [[0]*n for _ in M]
    for i in range(1,n):
        for j in range(1,n):
            g[i][j] = M[i-1][j-1] - g[i-1][j] - g[i][j-1] - g[i-1][j-1]
    return g


def geometric(M):
    # Separate implementation of S^-1 T^-1 sum_k (-B)^k, including the boundary.
    n = len(M)
    x = [[0]*n] + [[0]+row[:-1] for row in M[:-1]]
    total = [[0]*n for _ in M]
    for _ in range(2*n-3):
        for i,j in product(range(1,n), repeat=2):
            total[i][j] += x[i][j]
        x = [[0]*n]+[[0]+[-x[i-1][j]-x[i][j-1]-x[i-1][j-1]
                            for j in range(1,n)] for i in range(1,n)]
    assert not any(map(any,x))
    return total


def masks(depth, maximum):
    # Cover coordinates -depth through 4. Check the two inverse operators
    # on every matrix unit, hence by linearity on every array of this size.
    n = depth+5
    for a,b in product(range(n), repeat=2):
        M = [[0]*n for _ in range(n)]
        M[a][b] = 1
        assert geometric(M) == inverse(M)
    ix = [max(depth-i,0) for i in range(n)]
    patterns = Counter()
    for c in product(range(maximum+1), repeat=(depth+1)**2-1):
        coeff = (1,) + c
        M = [[coeff[a*(depth+1)+b] for b in ix] for a in ix]
        g = inverse(M)
        if min(map(min,g)) < 0:
            patterns["negative"] += 1
            continue
        selected = [(a,b) for a,b in product(range(2),repeat=2) if g[depth+a][depth+b]]
        assert len(selected) == 1
        for i in range(depth,n-2):
            assert g[i] == g[i+2]
            assert all(row[i] == row[i+2] for row in g)
        a,b = selected[0]
        assert g[depth+a][depth+b] == 1
        patterns[str(a)+str(b)] += 1
    return dict(depth=depth, max_multiplicity=maximum, operator_basis=n*n,
                arrays=sum(patterns.values()), counts=patterns)


def convolve(A,B):
    ans = Counter()
    for a,c in A.items():
        for b,d in B.items():
            ans[a*b] += c*d
    return Counter({k:v for k,v in ans.items() if v})


def signed_identity():
    # Signed dilation indices with exact rational arithmetic.
    checks = 0
    for p,q in ((2,3),(2,5),(3,5),(2,7)):
        for e in product((-1,1),repeat=4):
            s = tuple(x*y for x,y in zip(e,(1,p,q,p*q)))
            B = Counter(Fraction(x,s[-1]) for x in s[:-1])
            term = Counter({1:1})
            E = Counter()
            for k in range(9):
                for r,v in term.items():
                    E[Fraction(r)/s[-1]] += (-1)**k*v
                term = convolve(term,B)
                if k % 2 == 0:
                    assert convolve(E,Counter(s)) == Counter({1:1})+term
                    assert sum(E.values()) == (1+3**(k+1))//4
                    assert max(map(abs,term)) <= Fraction(1,min(p,q)**(k+1))
                    checks += 1
    return checks


def primitive_powers(n):
    # All powers of X in Z[X]/Phi_n.
    polys = {}
    for m in range(1,n+1):
        if n%m:
            continue
        r = [-1]+[0]*(m-1)+[1]
        for d,f in polys.items():
            if m%d == 0:
                q = [0]*(len(r)-len(f)+1)
                for j in reversed(range(len(q))):
                    q[j] = r[j+len(f)-1]
                    for i,c in enumerate(f):
                        r[i+j] -= c*q[j]
                assert not any(r)
                r = q
        polys[m] = r
    f = polys[n]
    a = [1]+[0]*(len(f)-2)
    powers = []
    for _ in range(n):
        powers.append(tuple(a))
        a = [x-a[-1]*y for x,y in zip([0]+a[:-1], f)]
    assert a == list(powers[0])
    return powers


def signatures(columns, maximum, sign):
    # Enumerate halves and match opposite remainders without looping over
    # all 2^30 whole vectors in the largest binary test.
    rows = defaultdict(list)
    def visit(i, current, w):
        if i == len(columns):
            rows[current].append(w)
            return
        for value in range(maximum+1):
            visit(i+1, current, w+(value,))
            current = tuple(x+sign*y for x,y in zip(current, columns[i]))
    visit(0, (0,)*len(columns[0]), ())
    return rows


def cells(primes, maximum):
    N = prod(primes)
    roots = primitive_powers(N)
    left = signatures(roots[:N//2], maximum, 1)
    right = signatures(roots[N//2:], maximum, -1)
    support = [tuple(p for p in primes if j%p) for j in range(N)]
    odd = {S for S in support if len(S)%2}
    D = prod(p-1 for p in primes)
    factor = {S:D//prod(p-1 for p in S) for S in set(support)}
    power = 2**(len(primes)-1)
    count = positive = 0
    for sig in left.keys() & right.keys():
        for a,b in product(left[sig],right[sig]):
            w = a+b
            count += 1
            mass = Counter()
            for j,z in enumerate(w):
                mass[support[j]] += z
            assert sum((-1)**len(S)*factor[S]*z for S,z in mass.items()) == 0
            assert sum(factor[S]*mass[S] for S in odd) >= D*w[0]
            if w[0]:
                positive += 1
                assert any((w[0]+mass[S])**power > prod(S)*w[0]**power for S in odd)
                if len(primes) == 2:
                    assert any((w[0]+mass[S])**7 > prod(S)**4*w[0]**7 for S in odd)
            if len(primes) == 2:
                p,q = primes
                # Reconstruct the two nonnegative families of equal-weight copies.
                u = [min(w[j::p]) for j in range(p)]
                v = [w[j]-u[j%p] for j in range(q)]
                assert all(x == u[j%p]+v[j%q] for j,x in enumerate(w))
    return dict(primes=primes, max_weight=maximum, vectors=(maximum+1)**N,
                vanishing=count, positive_origin=positive)


D = 10**10


def round_up(v):
    return -((-v.numerator*D)//v.denominator)


def radical(p, r):
    # Binary-search a rational upper bound on the positive r-th root.
    lo, hi = D, p*D
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**r >= p*D**r:
            hi = mid
        else:
            lo = mid
    assert lo**r < p*D**r <= hi**r
    return Fraction(hi,D)


def rectangle(r,s, primes):
    # Depth two, coordinates -2..2r-1 and -2..2s-1.
    I,J = 2*r+2,2*s+2
    steps = [(u,v) for u in range(r) for v in range(s) if u or v]
    term = {(r-1,s-1):1}
    series = Counter()
    for _ in range(I+J):
        series.update(term)
        nxt = Counter()
        for (a,b),c in term.items():
            for u,v in steps:
                if a+u < I and b+v < J:
                    nxt[a+u,b+v] -= c
        term = nxt
        if not term:
            break
    assert not term
    kernel = [(a,b,c) for (a,b),c in series.items() if c]
    counts = Counter()
    for tail in product(range(2), repeat=8):
        m = (1,)+tail
        M = [[m[3*max(2-i,0)+max(2-j,0)] for j in range(J)] for i in range(I)]
        g = [[0]*J for _ in range(I)]
        for i,j in product(range(I),range(J)):
            if i >= r-1 and j >= s-1:
                g[i][j] = M[i-r+1][j-s+1] - sum(g[i-u][j-v] for u,v in steps)
            assert g[i][j] == sum(c*M[i-a][j-b] for a,b,c in kernel if i>=a and j>=b)
        if min(map(min,g)) < 0:
            counts["negative"] += 1
            continue
        assert g[2:2+r] == g[2+r:]
        assert all(row[2:2+s] == row[2+s:] for row in g)
        active = [(i,j) for i,j in product(range(r),range(s)) if g[i+2][j+2]]
        assert len(active) == 1
        a,b = active[0]
        assert g[a+2][b+2] == 1
        counts["nonnegative"] += 1
    bounds = [round_up((radical(p,s)-1)/(p-1)+(radical(q,r)-1)/(q-1))
              for p,q in primes]
    assert max(bounds) < D
    return dict(r=r,s=s,**counts, upper_numerators=bounds)


def threshold(primes):
    # Outward rounding at every square root, with fixed denominator.
    total = Fraction(0)
    r = len(primes)
    for bits in product((0,1),repeat=r):
        if sum(bits)%2:
            S = [p for b,p in zip(bits,primes) if b]
            x = prod(S)*D
            for _ in range(r-1):
                x = isqrt(x*D-1)+1
            total += Fraction(x-D,D*prod(p-1 for p in S))
    top = round_up(total)
    assert top < D
    return top


if __name__ == '__main__':
    ps = [2,3,5,7,11,13,17,19,23,29,31,37]
    cases = [((2,3),6),((2,5),3),((2,7),1),((3,5),1),((2,3,5),1)]
    pairs = [pr for pr,maxweight in cases if len(pr)==2]
    print(dumps(dict(signed_products=signed_identity(),
                     masks=[masks(i,j) for i,j in [(1,3),(2,2),(3,1)]],
                     cells=[cells(p,m) for p,m in cases],
                     rectangle_primes=pairs, upper_denominator=D,
                     rectangles=[rectangle(r,s,pairs) for r,s in product(range(2,6),repeat=2)],
                     upper_numerator_over_10_pow_10={r:threshold(ps[:r]) for r in range(2,13)}),
                indent=2))
