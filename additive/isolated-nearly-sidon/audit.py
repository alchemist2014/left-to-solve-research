"""Exhaustive small support, representation-collision, and abstract sign tests."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
import json


def sign_moment(positions):
    support = set()
    sign = 1
    for index in positions:
        j, odd = divmod(index, 2)
        support ^= {j, j + 1} if odd else {j}
        if odd:
            sign = -sign
    return 0 if support else sign


def check_signs():
    for i in range(12):
        assert not sign_moment([i])
        for lag in range(1, 65):
            assert not sign_moment([i, i + lag])
        assert sign_moment([i, i + 1, i + 2]) == (0 if i % 2 else -1)
    return 12 * 64


def check(a, width, counters):
    n = len(a)
    reps = defaultdict(list)
    for x, y in combinations_with_replacement(a, 2):
        reps[x+y].append((x, y))
    S = set(reps)
    r = Counter(y-x for x,y in combinations(a,2))
    D = n*(n+1)//2-len(S)
    C = sum(len(reps[s])*(len(reps[s])-1) for s in S)
    B = sum(len(reps[2*x])-1 for x in a)
    g = max(map(len, reps.values()))
    coll = Counter()
    for fiber in reps.values():
        for outer, inner in combinations(sorted(fiber),2):
            x, w = outer
            y, z = inner
            assert x<y<=z<w and x+w == y+z
            first, second = y-x, z-x
            coll[(first,second)] += 1
    for shift in range(1,width+1):
        assert sum(count for ab,count in coll.items() if shift in ab) == r[shift]*(r[shift]-1)//2
        for other in range(shift+1,width+1):
            duplicates = coll[(shift,other)]
            assert duplicates <= min(r[other-shift],r[other+shift])
            assert r[shift]*(r[shift]-1)+r[other]*(r[other]-1) <= C+2*duplicates
            counters['two_shift_pairs'] += 1
    for d in range(1,width+1):
        I = sum(s-d not in S and s+d not in S for s in S)
        N = [sum(s+j*d in S for s in S) for j in range(4)]
        V = sum(s-d in S and s+d in S for s in S)
        assert I+2*N[1] == len(S)+V
        assert 2*N[2] <= N[3]+2*V+2*I
        L = sum((len(reps[s])-1)*(len(reps[s+2*d])-1) for s in S if s+2*d in S)
        K = 4*r[d]+r[3*d]-2*r[2*d]
        assert 16*I >= n*n-13*n-24*D-12*C-8*L+12*B-2*n*K
        assert max(2*K-5,0)**2 <= 17*(4*C+2)
        if g <= 2:
            # Square only positive remainders of the isolation lower bound.
            rem = max(n*n-18*n-56*D-16*I,0)
            assert rem*rem <= 17*n*n*(8*D+2)
        counters['finite_step_tests'] += 1


def main():
    counters=Counter()
    for size in range(1,13):
        for marks in combinations(range(12),size):
            check(marks,12,counters)
            counters['distinct_subsets']+=1
    counters['sign_pair_characters']=check_signs()
    print(json.dumps(dict(sorted(counters.items())),indent=2))


if __name__=='__main__':
    main()
