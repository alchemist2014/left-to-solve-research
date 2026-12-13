"""Finite checks of the transition and digit argument. Python 3.9+."""
from collections import Counter
from itertools import product
from json import dumps
from math import gcd


def array(profile,L):
    # The positive quadrant has M=1. Beyond depth L on either negative
    # axis M is zero. Recover g by solving each window for the last corner.
    start = 2*(L+2)
    end = start+3
    top = (end+L)//2+1
    Xmax,Ymax = end+20,top+12
    X,Y = Xmax+L+1,Ymax+L+1
    rows = [[0]*(X+3)]
    for j in range(Y):
        cur = [0]*(X+3)
        prev = rows[-1]
        for i in range(X):
            v = (profile[max(0,L+3-i)*(L+1)+max(0,L+1-j)]
                 if i>=3 and j>=1 else 0)
            v -= prev[i]+prev[i+1]+cur[i+2]
            if v<0:
                return None
            cur[i+3] = v
        rows.append(cur)

    def g(x,y):
        assert -L<=x<=Xmax and -L<=y<=Ymax
        return rows[y+L+1][x+L+3]
    selected = []
    for x in range(start,end+1):
        assert g(x,0)==g(x+2,0) and g(x,1)==g(x+2,1)
        assert all(g(x,t)==g(x,top) for t in range(top,Ymax+1))
        if g(x,top):
            selected.append(x)
    assert len(selected)==1
    x = selected[0]
    assert g(x,0)+g(x,1)==1
    y = 1+max(t for t in range(top) if g(x,t)==0)
    for k in range(5):
        assert all(g(x+4*k,j)==1 for j in range(y+2*k,Ymax+1))
        assert g(x+4*k+2,y+2*k)==1
    return x,y


def profiles(L,maximum):
    counts = Counter()
    for tail in product(range(maximum+1), repeat=(L+1)**2-1):
        anchor = array((1,)+tail,L)
        counts["tested"] += 1
        if anchor:
            counts["nonnegative"] += 1
            counts["last_zero_above_one"] += anchor[1]>2
    return dict(depth=L,maximum=maximum,**counts)


def vp(n,p):
    a = 0
    while n%p==0:
        n //= p
        a += 1
    return a


def four(m):
    D = (0,1,4,5)
    M = 144**m
    freq = [sum(x*144**j for j,x in enumerate(t)) for t in product(D,repeat=m)]
    # The witness points are given as numerators over M.
    atoms = [sum(x*18*144**j for j,x in enumerate(t)) for t in product(D,repeat=m)]
    assert len(set(atoms))==len(set(freq))==4**m
    assert max(atoms)<M and max(freq)*143<5*M
    count = 0
    for i,x in enumerate(freq):
        for y in freq[:i]:
            d = abs(x-y)
            k = 0
            while d%144==0:
                d //= 144
                k += 1
            assert k<m
            assert d%2 or (vp(d,2)==2 and d%3)
            # The corresponding independent binary choice cancels the pair.
            step = (72 if d%2 else 18)*144**(m-1-k)
            assert (step*abs(x-y))%M == M//2
            count += 1
    assert (4**m)**4 > M
    return dict(m=m,modulus=M,peak=len(freq),unordered_pairs=count)


def windows(a,H):
    # Each active pair has opposite eventual limits. Assign arbitrary
    # thresholds in {1,2,3} on one period and continue them by +2.
    stats = Counter()
    seen = set()
    for first in product(range(2),repeat=a):
        active = [x for x in range(H) if first[x%a]==(x//a)%2]
        for bits in product(range(2),repeat=H//2):
            selected = sorted(x+v*H for x,v in zip(active,bits))
            for initial in product((1,2,3),repeat=H//2):
                T = {x+2*H*j:t+2*j for x,t in zip(selected,initial) for j in range(8)}
                f = [min(x for x in T if T[x]>y) for y in (8,9,10)]
                assert f[2]==f[0]+2*H
                j = 1 if f[1]-f[0]>H else 2
                assert f[j]-f[j-1]>H
                z = f[j]-2*H
                y = j+8
                B = tuple(sorted(x-z for x in T if z<=x<f[j]))
                b = f[j-1]+H-z
                assert len(B)==H//2 and all(T[z+e]<=y for e in B)
                assert H<=b<2*H and b not in B and T[z+b-H]==y
                seen.add((B,b))
                stats["windows"] += 1
    return dict(a=a,H=H,patterns=len(seen),**stats),seen


def digits(p,q,H,B,b):
    N = p**(2*H)*q*q
    D = [0]
    atoms = [0]
    for e in B:
        D = [x+i*q*p**e for x in D for i in range(p)]
        atoms = [x+i*(N//p**(e+1)) for x in atoms for i in range(p)]
    K = min(p,q)
    D = [x+i*p**b for x in D for i in range(K)]
    step = N//(p**(b+1) if p<q else q)
    atoms = [(x+i*step)%N for x in atoms for i in range(K)]
    assert len(set(atoms))==len(set(D))==p**(H//2)*K
    assert 2*max(D)<N and len(D)**4>N
    for i,x in enumerate(D):
        for y in D[:i]:
            n = abs(x-y)
            e = vp(n,p)
            if e in B:
                assert N//gcd(N,n*(N//p**(e+1)))==p
            else:
                assert e==b and n%q and N//gcd(N,n*step)==K
    return len(D)*(len(D)-1)//2


def main():
    rows = []
    for a,H in ((1,2),(1,4),(2,4),(1,6),(2,8)):
        stats,patterns = windows(a,H)
        test = [(2,3),(3,2),(3,5),(3,7)] if H<=4 else [(2,3)]
        pairs = sum(digits(p,q,H,B,b) for B,b in patterns for p,q in test)
        rows.append(dict(**stats,prime_pairs=test,difference_tests=pairs))
    print(dumps(dict(profiles=[profiles(*c) for c in ((0,1),(1,3),(2,2),(3,1))],
                     base144=[four(i) for i in range(1,6)],extension=rows),indent=2))


if __name__ == "__main__":
    main()
