"""Exact Fourier and linear-program checks on finite cyclic groups."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from json import dumps
from math import gcd, prod


def vp(n,t):
    i = 0
    while n%t == 0:
        n //= t
        i += 1
    return i


def divisors(N):
    return sorted(prod(p**a for p,a in zip((2,3,5),powers))
                  for powers in product(*(range(1+vp(N,t)) for t in (2,3,5))))


def ramanujan(d,x):
    # Group equal-order characters using Mobius inversion.
    total = 0
    for u in divisors(gcd(d,x)):
        exps = [vp(d//u,t) for t in (2,3,5)]
        if max(exps) <= 1:
            total += (-1)**sum(exps)*u
    return total


def optimum(E,C,S):
    # Variables are total masses on point classes of orders e in E.
    # The first column corresponds to the origin. Add one artificial
    # normalization variable, with negative objective coefficient.
    n,m = len(E),1+len(S)
    I = [[int(i==j) for j in range(m)] for i in range(m)]
    T = [list(map(F,[C[d,e] for e in E]+[I[i][0]]+I[i]))
         for i,d in enumerate([1]+sorted(S))]
    basis = [n]+[None]*(m-1)
    def pivot(i,j):
        basis[i] = j
        T[i] = [x/T[i][j] for x in T[i]]
        for u,row in enumerate(T):
            if u!=i and row[j]:
                T[u] = [x-row[j]*y for x,y in zip(row,T[i])]
    # The last block keeps the transformed identity for the dual. The
    # artificial column is also the transformed right hand side.
    for i in range(1,m):
        pivot(i,next(j for j in range(n) if T[i][j]))
    def reduced(j):
        return sum(T[i][j]*(int(t==0)-int(t==n)) for i,t in enumerate(basis))
    seen = set()
    while True:
        assert tuple(basis) not in seen
        seen.add(tuple(basis))
        j = next((j for j in range(n+1) if (int(j==0)-int(j==n))>reduced(j)),None)
        if j is None:
            break
        i = min((i for i in range(m) if T[i][j]>0),
                key=lambda i:(T[i][n]/T[i][j],basis[i]))
        pivot(i,j)
    assert n not in basis
    z = dict.fromkeys(E,F(0))
    for i,j in enumerate(basis):
        z[E[j]]=T[i][n]
    y = {d:reduced(n+1+i) for i,d in enumerate([1]+sorted(S))}
    assert z[1]==y[1]>0
    K = {e:sum(c*C[d,e] for d,c in y.items())/y[1] for e in E}
    return z,K


def check_pair(N,P,r,E,C,S,z,K,brute=False,disjoint=True):
    # K lists point values by order. z lists orbit masses. Use the
    # transpose Ramanujan transform on the actual point values.
    phi = {d:C[d,1] for d in E}
    assert sum(phi.values())==N and sum(z.values())==1 and min(z.values())>=0
    assert min(K.values())>=0 and sum(phi[e]*K[e] for e in E)==N
    assert K[1]*z[1]==1
    assert all(z[e]/phi[e]<=z[1] for e in E)
    for d in E:
        if d!=1 and d not in S:
            assert sum(K[e]*C[e,d] for e in E)==0
    mu = {d:sum(z[e]*C[d,e] for e in E)/phi[d] for d in E}
    assert all(mu[d]==0 for d in S)
    assert all(abs(x)<=1 for x in mu.values())
    assert all(phi[e]*C[d,e]==phi[d]*C[e,d] for d in E for e in E)
    missing = 0
    prob0 = F(0)
    for d in E:
        orders = [d//gcd(d,P**j) for j in range(r)]
        count = sum(h in S for h in orders)
        assert not disjoint or count <= 1
        if not count:
            missing += phi[d]
        value = prod(mu[h] for h in orders)
        assert not count or value==0
        prob0 += value*phi[d]/N
    assert z[1]**r <= prob0 <= F(missing,N)
    assert K[1]**r*missing>=N
    if brute:
        # Independently multiply the dilated laws in point coordinates.
        law = {x:z[N//gcd(x,N)]/phi[N//gcd(x,N)] for x in range(N)}
        dist = {0:F(1)}
        for j in range(r):
            nxt = Counter()
            for x,w in law.items():
                if w:
                    for y,v in dist.items():
                        nxt[(P**j*x+y)%N] += w*v
            dist = nxt
        assert prob0==dist[0]
    return missing


def shells(P,R,r,t,a,b,E,C):
    N = P**R
    cutoff = R+min(x//y for x,y in zip(b,a))
    g = [prod(prime**min(R*y,max(0,i*y-x)) for prime,y,x in zip(t,a,b))
         for i in range(cutoff+2)]
    layers = [(g[i],g[i+1]) for i in range(0,cutoff+1,r) if g[i]!=g[i+1]]
    S = {d for d in E if any((N//d)%x==0 and (N//d)%y for x,y in layers)}
    if (P,R,r,b)==(6,2,2,(2,0)):
        assert min(vp(18,2)+2,vp(18,3))==2
        assert min(vp(54,2)+2,vp(54,3))==3
        assert 2 not in S
    # Enumerate all attainable minima for each order, including lifts of
    # saturated valuations. The least unsaturated level caps the minimum.
    for d in E[1:]:
        v = [vp(N//d,z) for z in t]
        fixed = [(i+z)//y for i,z,y in zip(v,b,a) if i<R*y]
        top = min(fixed)
        levels = [range(min(top,(i+z)//y),top+1) if i==R*y else [(i+z)//y]
                  for i,z,y in zip(v,b,a)]
        assert (d in S)==all(min(L)%r==0 for L in product(*levels))
    K = {e:prod(1+(y//x)*(x%e==0)-(y%e==0) for x,y in layers) for e in E}
    sums = [0]
    for x,y in layers:
        sums = [v+i*(N//y) for v in sums for i in range(y//x)]
    assert len(set(sums))==len(sums) and max(sums)<N
    counts = Counter(N//gcd(x,N) for x in sums)
    z = {e:F(counts[e],len(sums)) for e in E}
    missing = check_pair(N,P,r,E,C,S,z,K)
    B = max((x+y-1)//y for x,y in zip(b,a))
    assert missing <= P**min(R,B+r-1)
    if not any(b):
        assert K[1]==P**((R+r-1)//r)
    return missing,K[1]


def nonnested(P,R,r,t,a,E,C):
    # Shift the phase by one precisely where all prime levels agree.
    N = P**R
    def mask(levels):
        return min(levels)>=0 and (min(levels)-int(min(levels)==max(levels)))%r==0
    def window(v):
        return sum(mask([x//i+j for x,i in zip(v,a)]) for j in range(r))
    for v in product(*(range(-r*i,R*i+1) for i in a)):
        assert window(v)==window([min(0,x) for x in v])
        if min(v)>=0:
            assert window(v)==1
    S = {d for d in E[1:] if mask([vp(N//d,x)//i for x,i in zip(t,a)])}
    z,K = optimum(E,C,S)
    missing = check_pair(N,P,r,E,C,S,z,K,brute=(N<=216))
    assert missing<=P**(r-1)
    case = dict(P=P,R=R,r=r,orders=sorted(S),missing=missing,peak=str(K[1]))
    if P==6 and R==3 and r==2:
        case.update(point_orders=E,kernel=[str(K[e]) for e in E],
                    orbit_masses=[str(z[e]) for e in E])
    return case


def unrestricted():
    # Here preimages can overlap. The general atom bound needs only
    # the number of frequencies outside their union.
    N,P = 36,6
    E = divisors(N)
    C = {(d,e):ramanujan(d,N//e) for d in E for e in E}
    stats = Counter()
    example = None
    for bits in product(range(2),repeat=len(E)-1):
        S = {d for d,b in zip(E[1:],bits) if b}
        z,K = optimum(E,C,S)
        for r in (2,3):
            missing = check_pair(N,P,r,E,C,S,z,K,disjoint=False)
            overlap = any(sum(d//gcd(d,P**j) in S for j in range(r))>1 for d in E)
            stats["cases"] += 1
            stats["overlap"] += overlap
            stats["nonintegral_peak"] += K[1].denominator!=1
            if r==2 and overlap and missing<=3 and 1<K[1]<N and example is None:
                example = dict(r=r,orders=sorted(S),missing=missing,point_orders=E,
                               kernel=[str(K[e]) for e in E],orbit_masses=[str(z[e]) for e in E])
    assert example
    return dict(**stats,example=example)


def main():
    stats = Counter()
    cases = []
    for P in (6,10,12,30):
        t = [x for x in (2,3,5) if P%x==0]
        a = [vp(P,x) for x in t]
        for R in range(2,4 if P==30 else 5):
            N = P**R
            E = divisors(N)
            C = {(d,e):ramanujan(d,N//e) for d in E for e in E}
            for r in (2,3):
                for b in product(*(range(y+2) for y in a)):
                    missing,peak = shells(P,R,r,t,a,b,E,C)
                    stats["shell_cases"] += 1
                    stats["no_offsets"] += not any(b)
                    stats["tight_atom_bound"] += peak**r*missing==N
                    stats["nonvacuous_bound"] += missing<N
                if R<=3 and not (P==30 and R==3):
                    cases.append(nonnested(P,R,r,t,a,E,C))
    print(dumps(dict(totals=stats,phase_masks=cases,unrestricted=unrestricted()),indent=2))


if __name__ == "__main__":
    main()
