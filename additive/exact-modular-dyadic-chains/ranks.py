"""Exact strong-radius and rank-descent checks, using only integers."""
from collections import Counter
from itertools import combinations
from math import gcd
import json


def centered(x, N):
    x %= N
    return min(x,N-x)


def is_distinct(coins, N):
    bits = 1
    mask = (1 << N)-1
    for c in coins:
        c %= N
        rotated = ((bits << c) & mask) | (bits >> (N-c))
        if bits & rotated:
            return False
        bits |= rotated
    return True


def longest_run(coins, N):
    present = set(coins)
    longest = 0
    for start in coins:
        seen = set()
        x = start
        while x in present and x not in seen:
            seen.add(x)
            x = centered(2*x,N)
        longest = max(longest,len(seen))
    return longest


def check_radius(R,M,t,N):
    if M >= 2*t:
        assert 3*R >= N
    if M > 2*t:
        assert 12*(t+1)*R >= 4*(t+1)*N+M


def unrestricted(totals):
    for n in range(2,6):
        for t in range(1,16,2):
            N = (1 << n)+t
            for A in combinations(range(1,N//2+1),n):
                totals['ordinary_candidates'] += 1
                if not is_distinct(A,N):
                    continue
                totals['ordinary_exact_sets'] += 1
                for d in range(2,N):
                    if N % d == 0:
                        m = sum(x%d==0 for x in A)
                        assert (1 << m) <= t
                M = 1 << longest_run(A,N)
                check_radius(max(A),M,t,N)
                totals['ordinary_chain_2t'] += M >= 2*t
                totals['ordinary_chain_strict'] += M > 2*t


def perturbations(M,t,k,totals):
    Q = 1 << k
    N = M*Q+t
    lows = [1 << i for i in range(M.bit_length()-1)]
    units = [v for v in range(1,N//2+1) if gcd(v,N)==1]
    # Absolute signs of individual tails preserve modular distinctness.
    candidates = [i for i in range(M,N//2+1) if i % M <= t]
    for tail in combinations(candidates,k):
        totals['tail_tuples'] += 1
        starts = [0]
        for coin in tail:
            starts += [(a+coin)%N for a in starts]
        ordered = sorted(starts)
        if min(b-a for a,b in zip(ordered,ordered[1:]+[N])) < M:
            continue
        assert is_distinct(lows+list(tail),N)
        totals['separated_tails'] += 1
        rank = {a:i for i,a in enumerate(ordered)}
        s = [rank[a] for a in tail]
        e = [a-M*z for a,z in zip(tail,s)]
        assert all(0<=w<=t for w in e)
        assert sorted((a&(-a)).bit_length()-1 for a in s)==list(range(k))
        weights = []
        for a,j,w in zip(tail,s,e):
            g = j & -j
            defect = Q*w-t*j
            assert defect % g == 0 and (defect//g) % 2 == 1
            assert abs(defect) <= t*g
            assert (Q*a-defect)%N == 0
            weights.append(abs(defect))
        assert is_distinct(weights+[x*Q for x in lows],N)
        totals['bounded_multiplier_forms'] += 1
        for u in (1,3,11):
            new_N = Q*u+t
            new = [u*a+w for a,w in zip(s,e)]
            for mask,old in enumerate(starts):
                idx = [j for j in range(k) if mask & (1 << j)]
                j = rank[old]
                assert sum(s[p] for p in idx)%Q == j
                assert sum(new[p] for p in idx)%new_N == u*j+old-M*j
            totals['recontractions'] += 1
        for v in units:
            R = max(centered(v*a,N) for a in lows+list(tail))
            check_radius(R,M,t,N)
            totals['signed_unit_radius_tests'] += 1


def main():
    totals = Counter()
    unrestricted(totals)
    jobs = [(M,t,k) for t in (1,3,5,7,9) for M in (8,16,32,64)
            for k in (1,2,3) if M>t]
    for params in jobs:
        perturbations(*params,totals)
    print(json.dumps(dict(ranges={'unrestricted_n':[2,5],'odd_t':[1,15],
                          'tail_grid':jobs},checks=dict(totals)),indent=2))


if __name__ == '__main__':
    main()
