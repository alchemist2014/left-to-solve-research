"""All partitions for three exterior points and two offending noncentral sums.
Use exact rational elimination, including the whole of every rank-deficient kernel.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import gcd, lcm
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

def equations(E,central=False):
    result = []
    for x,y in zip(E,reversed(E)):
        if x>=y:
            break
        row = [0]*11
        row[x] = row[y] = 1
        if not central:
            row[E[len(E)//2]] -= 2
        result.append(row)
    return result

def check(A,s):
    def sums(X):
        return Counter(x+y for x,y in combinations_with_replacement(X,2))
    O = [x for x in A if s-x not in A]
    diff = Counter(y-x for x,y in combinations(A,2))
    bad = sorted(x for x,q in sums(A).items() if q>3)
    assert max(diff.values())==4 and len(O)==3 and len(bad)==3 and s in bad
    assert all(sums(A)[x]==4 for x in bad)
    for x in A:
        assert max(sums(set(A)-{x}).values())>3
    wins = [p for p in combinations(A,2) if max(sums(set(A)-set(p)).values())<=3]
    keep = sum(set(O).isdisjoint(p) for p in wins)
    assert (len(wins),keep)==(40,16)
    return dict(A=A,s=s,exterior=O,excessive=bad,winning_pairs=len(wins),keep_all=keep)

def run():
    counts,dimensions,examples = Counter(),Counter(),set()
    for O in combinations(range(11),3):
        F = tuple(i for i in range(11) if i not in O)
        core = equations(F,True)
        for rest in combinations(F[1:],3):
            U = (F[0],)+rest
            V = tuple(i for i in F if i not in U)
            basis = kernel(11,core+equations(sorted(U+O))+equations(sorted(V+O)))
            dimensions[len(basis)] += 1
            if not basis:
                counts['zero'] += 1
                continue
            M = tuple(zip(*basis))
            if len(set(M))!=11 or any(tuple(-v for v in M[j]) in M for j in O):
                counts['forced_equal_or_exterior_mate'] += 1
                continue
            if len(basis)>1:
                gaps = Counter(tuple(y-x for x,y in zip(p,q)) for p,q in combinations(M,2))
                if max(gaps.values())<=4:
                    raise ArithmeticError(('unresolved subspace',O,U,basis))
                counts['forced_excess_difference'] += 1
                continue
            z = basis[0]
            if z[0]>z[-1]:
                z = tuple(-x for x in z)
            if any(x>=y for x,y in zip(z,z[1:])):
                counts['wrong_order'] += 1
                continue
            if max(Counter(y-x for x,y in combinations(z,2)).values())>4:
                counts['excess_difference'] += 1
                continue
            step = gcd(*(x-z[0] for x in z))
            assert (-2*z[0])%step==0
            A,s = tuple((x-z[0])//step for x in z),(-2*z[0])//step
            examples.add((A,s))
            counts['accepted'] += 1
    assert sum(dimensions.values())==sum(counts.values())==5775
    def mirror(A,s):
        return tuple(A[-1]-x for x in reversed(A)),2*A[-1]-s
    assert all(mirror(*p) in examples for p in examples)
    return dict(outcomes=counts,nullities=dimensions,
                representatives=[check(*p) for p in sorted(examples) if p<=mirror(*p)],
                normalized=[check(*p) for p in sorted(examples)])

if __name__=='__main__':
    print(json.dumps(run(),indent=2,sort_keys=True))
