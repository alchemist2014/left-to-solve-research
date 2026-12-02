"""Independent exact checks of gap clipping, comparison law and cut transfer."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import isqrt
import json


def sums(points):
    return sorted(a + b for a, b in combinations_with_replacement(points, 2))


def excess(gaps, threshold):
    return sum(max(0, g - threshold) for g in gaps)


def check_integer(points, counts):
    z = sums(points)
    if len(z) != len(set(z)):
        return
    counts["integer_parents"] += 1
    n, d = len(points), points[-1]
    gaps = [b-a for a,b in zip(z,z[1:])]
    width = max(n*n, d)
    k = isqrt((width**2-1)//n) + 1
    a = Q(n, width+k)
    v = n*k + k*(k-1) - (n*k)**2/Q(width+k)
    for x in sorted({Q(0), Q(d,2), Q(2*d+1,3), Q(d)}):
        if x>d:
            continue
        left_count=sum(i<=x for i in z)
        right_count=sum(i>=2*d-x for i in z)
        # K(x) = rational_part + coeff*sqrt(radicand). Compare by squaring.
        rad = (x+k)*v/k**2
        ax, c0 = a*x, a*k
        rational = ax**2/4 + ax*c0 + (c0**2+rad)/2 + (ax+c0)/2
        coeff = ax+c0+Q(1,2)
        for mass in (left_count,right_count):
            assert mass<=rational or (mass-rational)**2 <= coeff**2*rad
            counts["exact_unrounded_envelopes"] += 1
        for u in (Q(0),Q(1,2),Q(1),Q(3,2),Q(2),Q(5,2),Q(4),Q(7)):
            assert excess(gaps,u)>=2*x-u*(left_count+right_count)
            counts["rational_window_clips"] += 1


def check_cyclic(points,m,counts):
    n=len(points)
    if len({(a-b)%m for a in points for b in points if a!=b})!=n*(n-1):
        return
    counts["cyclic_parents"] += 1
    if m>n*n:
        counts["sparse_modulus_parents"] += 1
    first=[]
    distances=[]
    for origin in range(m):
        w, j=min(((b-origin)%m,b) for b in points)
        first.append(j)
        distances.append(w)
    wtail=[sum(w>=k for w in distances) for k in range(m+1)]
    for k in range(1,m+1):
        assert wtail[k]*(n+k-1) <= m*(n+k-1) - n*n*k
        counts["all_modulus_void_tests"] += 1
    for e in range(1,n+1):
        maxmass=max(sum(j in subset for j in first) for subset in combinations(points,e))
        for k in range(1,m+1):
            assert maxmass<=e*k+wtail[k]
            counts["ambient_subset_cutoffs"] += 1
        # maxmass <= m-(n-sqrt(e(n-1)))²+e. Avoid square roots.
        lhs=maxmass-m+n*n+e*(n-1)-e
        assert lhs<=0 or lhs**2<=4*n*n*e*(n-1)
        counts["optimized_all_modulus_tests"] += 1


def compare_law(counts):
    def f(j):
        return Q(4-j) if j<=2 else Q(4,j)
    def p(j):
        return Q(0) if j<2 else Q(1,3) if j==2 else Q(8,j*(j*j-1))
    for k in range(1,300):
        assert f(k-1)-2*f(k)+f(k+1)==p(k)
        counts["law_curvatures"]+=1
    for cap in (2,3,9,70):
        pm=sum(p(j) for j in range(1,cap+1))
        mean=sum(j*p(j) for j in range(1,cap+1))
        missing=f(cap)-f(cap+1)
        assert pm+missing==1 and mean+f(cap)+cap*missing==4
        counts["exact_mass_and_mean_tails"]+=1
    # A convex sequence with a negative affine part and geometric curvatures.
    phi=[Q(17),Q(14)]
    for k in range(1,35):
        phi.append(2*phi[-1]-phi[-2]+Q(1,2**k))
    for j in range(35):
        assert phi[j]==17-3*j+sum(Q(1,2**k)*max(j-k,0) for k in range(1,35))
        counts["hinge_tests"]+=1


def main():
    counts=Counter()
    for n in (3,4,5):
        for rest in combinations(range(1,13),n-1):
            check_integer((0,*rest),counts)
    for m in range(7,22):
        for n in (3,4,5):
            if n*(n-1)>=m:
                continue
            for rest in combinations(range(1,m),n-1):
                check_cyclic((0,*rest),m,counts)
    for q in (2,3,4,5):
        n, v=q+1,q*q+q+1
        base=next((0,1,*rest) for rest in combinations(range(2,v),n-2)
                  if len({(a-b)%v for a in (0,1,*rest) for b in (0,1,*rest)
                          if a!=b})==v-1)
        for m in (2*v,3*v+1,4*v-1):
            assert len({(a-b)%m for a in base for b in base if a!=b})==v-1
            weight=sum(min(base,key=lambda b:(b-origin)%m)==0 for origin in range(m))
            assert weight==m-max(base) and weight>=m-(n*n-n)
            counts["embedded_perfect_difference_sets"]+=1
    compare_law(counts)
    print(json.dumps(dict(sorted(counts.items())),indent=2))


if __name__=="__main__":
    main()
