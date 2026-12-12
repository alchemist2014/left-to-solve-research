"""All rank patterns at two exterior marks and one central excess.
Every coordinate is symbolic until the full rational kernel is computed.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import gcd, lcm, comb
import json

def kernel(n, equations):
    """Return an integral basis over Q of the homogeneous solution space."""
    pivots = []
    free = set(range(n))
    for row in equations:
        v = list(map(Fraction, row))
        for j, u in pivots:
            if v[j]:
                v = [x - v[j] * y for x, y in zip(v, u)]
        if any(v):
            j = next(i for i in range(n) if v[i])
            free.remove(j)
            pivots.append((j, [x / v[j] for x in v]))
    basis = []
    for k in sorted(free):
        v = [0] * n
        v[k] = 1
        for j, u in reversed(pivots):
            v[j] = -sum(a*x for a,x in zip(u, v))
        den = lcm(*(x.denominator for x in v))
        sol = tuple(int(x*den) for x in v)
        assert all(sum(a*x for a,x in zip(row,sol)) == 0 for row in equations)
        basis.append(sol)
    return basis

def audit(A, s, b, L):
    """Directly check each retained normalized set and the optimal deletions."""
    g = (b+1)//2
    def sums(X):
        return Counter(x+y for x,y in combinations_with_replacement(X,2))
    O = tuple(x for x in A if s-x not in A)
    F = tuple(x for x in A if s-x in A)
    assert len(O) == 2 and len(F) == b+3 and all(2*x != s for x in A)
    assert max(Counter(y-x for x,y in combinations(A,2)).values()) <= b
    counts = sums(A)
    assert counts[s] == g+1
    bad = sorted(t for t in counts if t != s and counts[t] > g)
    assert len(bad) == L
    rows = [tuple(x for x in F if t-x in A) for t in bad]
    def safe(removed):
        return max(sums(tuple(x for x in A if x not in removed)).values()) <= g
    assert not any(safe((x,)) for x in A)
    pairs = [pair for pair in combinations(A,2) if safe(pair)]
    assert pairs
    return dict(A=A, s=s, outside=O, bad=bad, core_rows=rows,
                optimal_pairs=len(pairs), keep_both=sum(set(p).isdisjoint(O) for p in pairs))

def classify(b, L):
    n = b+5
    counts = Counter()
    profiles = Counter()
    solutions = set()
    def equation(i, j, m=None):
        v = [0]*n
        v[i] += 1
        v[j] += 1
        if m is not None:
            v[m] -= 2
        return v
    for O in combinations(range(n),2):
        F = tuple(i for i in range(n) if i not in O)
        center = [equation(i,j) for i,j in zip(F,reversed(F)) if i < j]
        rows = []
        for U in combinations(F,b):
            E = sorted(O+U)
            m = E[len(E)//2]
            eqs = [equation(i,j,m) for i,j in zip(E,reversed(E)) if i<j]
            rows.append((set(U),m,eqs))
        for group in combinations(rows,L):
            U,midpoints,eqs = zip(*group)
            if set.intersection(*U) or len(set(midpoints)) != L:
                continue
            if any(len(X & Y)>b-2 for X,Y in combinations(U,2)):
                continue
            Y = kernel(n, center+[v for part in eqs for v in part])
            profiles[len(Y)] += 1
            if not Y:
                counts['zero_space'] += 1
                continue
            # A coordinate identity on a basis holds throughout the subspace.
            cols = list(zip(*Y))
            if len(set(cols)) < n:
                counts['forced_equal_marks'] += 1
                continue
            if any(tuple(-x for x in cols[j]) in cols for j in O):
                counts['forced_exterior_mate'] += 1
                continue
            if len(Y) != 1:
                raise AssertionError(('unresolved subspace',b,L,O,U,Y))
            z = Y[0]
            if z[0] > z[-1]:
                z = tuple(-x for x in z)
            if any(x>=y for x,y in zip(z,z[1:])):
                counts['wrong_order'] += 1
                continue
            if max(Counter(y-x for x,y in combinations(z,2)).values())>b:
                counts['difference_cap'] += 1
                continue
            step = gcd(*(x-z[0] for x in z))
            assert (-2*z[0])%step == 0
            solutions.add((tuple((x-z[0])//step for x in z), (-2*z[0])//step))
            counts['accepted'] += 1
    assert sum(profiles.values()) == sum(counts.values())
    normalized = [audit(A,s,b,L) for A,s in sorted(solutions)]
    for A,s in solutions:
        assert (tuple(A[-1]-x for x in reversed(A)), 2*A[-1]-s) in solutions
    return dict(b=b,L=L,raw=comb(n,2)*comb(comb(b+3,b),L),after_filter=sum(profiles.values()),
                nullities=profiles,outcomes=counts,normalized=normalized)

if __name__ == '__main__':
    print(json.dumps([classify(3,2),classify(3,3),classify(5,3)],sort_keys=True,indent=2))
