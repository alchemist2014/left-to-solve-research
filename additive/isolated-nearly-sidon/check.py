"""Exhaust exact pair fibers, shifted quadruples, and partial doublets."""
import json
from collections import Counter
from itertools import combinations, combinations_with_replacement, product

def correlation(f, k):
    return sum(v * f.get(t + k, 0) for t, v in f.items())

def data(a):
    n = len(a)
    u = Counter(x+y for x,y in combinations_with_replacement(a, 2))
    r = Counter(x-y for x in a for y in a)
    h = Counter(x+y for x in a for y in a)
    v = {s: t-1 for s,t in u.items()}
    D = sum(v.values())
    C = sum(t*(t-1) for t in u.values())
    B = sum(v[2*x] for x in a)
    E = correlation(r, 0)
    M = max((t for k,t in r.items() if k), default=0)
    assert E == correlation(h, 0) == 2*n*n-n+4*C-4*B
    assert M*(M-1) <= 2*D
    return u,r,h,v,D,C,B,E,M

def check(a, steps):
    n = len(a)
    u,r,h,v,D,C,B,E,M = data(a)
    for d in steps:
        N = {j:sum(s+j*d in u for s in u) for j in (1,2,3)}
        Q = {j:correlation(r,j*d) for j in N}
        I = sum(s-d not in u and s+d not in u for s in u)
        V = sum(s-d in u and s+d in u for s in u)
        L = correlation(v,2*d)
        K = 4*r[d]+r[3*d]-2*r[2*d]
        assert r[d]*(r[d]-1)+r[3*d]*(r[3*d]-1) <= C+2*n
        assert (4*r[d]+r[3*d])**2 <= 17*(C+4*n)
        assert I+2*N[1] == len(u)+V
        assert 2*N[2] <= N[3]+2*V+2*I
        assert all(Q[j]==correlation(h,j*d) and Q[j]>=4*N[j]-4*n for j in N)
        assert Q[2] <= 4*N[2]+8*D+4*L
        assert 4*Q[1]+Q[3] <= 3*(E-n*n)+2*Q[2]+2*n*K
        assert 16*I >= n*n-13*n-24*D-12*C-8*L+12*B-2*n*K
        assert 16*I >= n*n-13*n-16*D-20*C-10*n*M
    return int(C == 0), int(max(u.values()) <= 2)

def main():
    totals = Counter()
    for n in range(1,14):
        for a in combinations(range(13), n):
            sidon, b22 = check(a, range(1,14))
            totals.update(sets=1, sidon=sidon, B22=b22, set_steps=13)
    for k in range(1,16):
        for q in range(k+1):
            for d in (1,3,17):
                M = 4*d
                a = tuple(z for i in range(k) for z in ([M*3**i,M*3**i+d] if i<q else [M*3**i]))
                u,_,_,_,D,C,_,_,_ = data(a)
                assert D == q*(q-1)//2 and C == 2*D and max(u.values()) <= 2
                assert sum(s-d not in u and s+d not in u for s in u) == (k-q)*(k-q+1)//2
                totals['thickened_constructions'] += 1
    for k in range(1,8):
        for steps in product((0,1,3),repeat=k):
            a = [10*3**j+t for j,step in enumerate(steps) for t in ([0,step] if step else [0])]
            u,r,_,_,D,C,_,_,_ = data(a)
            q1, q3 = steps.count(1), steps.count(3)
            assert (r[1], r[2], r[3]) == (q1, 0, q3)
            assert 2*D == C == q1*(q1-1)+q3*(q3-1)
            assert max(u.values()) <= 2
            totals['mixed_constructions'] += 1
    for half_period in range(4,13):
        length = 2*half_period
        # Enumerate all seeds. Test stationary expectations exactly by averaging
        # the edges starting at 0 and 1; every site is 2-shift invariant in law.
        inputs = 2**half_period
        singles = isolated = 0
        lag_counts = Counter()
        for seed in product((-1,1), repeat=half_period):
            signs = []
            for j,z in enumerate(seed):
                signs.extend([z,-z*seed[(j+1)%half_period]])
            for j in (0,1):
                singles += signs[j] == 1
                isolated += signs[j] == -1 and signs[j+1]==1 and signs[j+2]==-1
                for lag in range(1,length):
                    lag_counts[lag] += signs[j]==signs[(j+lag)%length]==1
        assert singles == inputs and 8*isolated == inputs
        assert all(2*t==inputs for t in lag_counts.values()) and len(lag_counts)==length-1
        totals['cyclic_sign_seed_assignments'] += inputs
    print(json.dumps(dict(sorted(totals.items())),indent=2))

if __name__ == '__main__':
    main()
