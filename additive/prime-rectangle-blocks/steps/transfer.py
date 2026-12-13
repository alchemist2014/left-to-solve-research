"""Checks of step transfer with exact integer inequalities. Python 3.9+."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from json import dumps
from math import comb, factorial, gcd, lcm, prod


def reduced(a,b):
    return max(a,b)//gcd(a,b)


def intersection(a,d,m,b,e,l):
    # Exact first value, stride and size by the two congruences.
    g,step = gcd(d,e),lcm(d,e)
    if (b-a)%g:
        return 0,step,0
    j = ((b-a)//g)*pow(d//g,-1,e//g) % (e//g)
    first = a+d*j
    first += ((max(a,b)-first+step-1)//step)*step
    last = min(a+d*(m-1),b+e*(l-1))
    return first,step,max(0,1+(last-first)//step)


def check(name,A,c,P,gamma):
    n,h,K = len(A),len(c),len(P)
    N,L = n**h,sum(map(abs,c))
    mult = list(Counter(c).values())
    C = prod(factorial(r) for r in mult)
    V = prod(comb(n+r-1,r) for r in mult)
    g,t = gamma.numerator,gamma.denominator
    # Each progression is (start, positive step, length).
    W = [set(range(a,a+d*m,d)) for a,d,m in P]
    U = set().union(*W)
    tails = [sum(a*x for a,x in zip(c[2:],xs)) for xs in product(A, repeat=h-2)]
    S = {c[0]*x+c[1]*y+b for x,y,b in product(A,A,tails)}
    D,E = V-len(S), len(S^U)
    assert D >= 0 and 2*t*E <= g*N and len(U) <= 2*N
    keep = [i for i in range(K) if len(W[i])*t >= g*N]
    assert len(keep) >= 2
    step = [p[1] for p in P]
    R = [[reduced(d,e) for e in step] for d in step]
    terminal = 2*C*(1+D+E)*(4*K*t)**h <= N*g**h
    cap = Fraction(4*C*L*(4*K*t)**h,g**h)
    # For each retained progression and each of the first two coordinates,
    # select an actual largest fiber over all values of the other inputs.
    fibers,counts,missed = {},{},{}
    stats = Counter()
    for z,i in product((0,1),keep):
        p,q = c[z],c[1-z]
        offsets = {q*y+b for y,b in product(A,tails)}
        shift,B = max(((u,tuple(x for x in A if p*x+u in W[i])) for u in sorted(offsets)),
                      key=lambda item:len(item[1]))
        assert 2*t*len(B) >= g*n
        fibers[z,i] = B
        # Record hits for every fixed second mark. Repeated tail sums
        # retain multiplicities. Each AP is tested, including short APs.
        for y in A:
            hits, absent = [0]*K,0
            for b in tails:
                vals = [p*x+q*y+b for x in B]
                absent += sum(v not in U for v in vals)
                for k in range(K):
                    good = [x for x,v in zip(B,vals) if v in W[k]]
                    r = R[i][k]
                    first,stride,size = intersection(P[i][0]-shift,step[i],len(W[i]),
                                                    P[k][0]-q*y-b,step[k],len(W[k]))
                    assert (size-1)*r <= 2*N
                    _,dy,pre = intersection(first,stride,size,first-first%abs(p),
                                             abs(p),2+size*stride)
                    assert len(good) <= pre <= size
                    spacing = dy//abs(p)
                    if good:
                        assert all((x-good[0])%spacing == 0 for x in good)
                        assert (good[-1]-good[0])*r <= 2*N*spacing
                    assert len(good)**h*r <= C*((1+D)*r + 2*N*L)
                    hits[k] += len(good)
                    stats["fiber_AP_tests"] += 1
            counts[z,i,y] = hits
            missed[z,i,y] = absent
    maxR = max(R[i][j] for i,j in product(keep,repeat=2))
    common = lcm(*(step[i] for i in keep))
    splits = []
    for i in keep:
        classes = defaultdict(list)
        for x in sorted(W[i]):
            classes[x%common].append(x)
        assert all(y-x == common for row in classes.values() for x,y in zip(row,row[1:]))
        assert len(classes) <= common//step[i] <= maxR**(len(keep)-1)
        splits.append(len(classes))
    assert len(U-set().union(*(W[i] for i in keep)))*t <= K*g*N
    for i,j in product(keep,repeat=2):
        B,F = fibers[0,i],fibers[1,j]
        total = len(B)*len(F)*n**(h-2)
        assert 4*total*t*t >= g*g*N
        miss = sum(missed[0,i,y] for y in F)
        assert miss == sum(missed[1,j,x] for x in B)
        assert miss <= C*(D+E) and 2*C*(D+E) <= total
        if miss:
            stats["pairs_with_misses"] += 1
        captures = []
        for k in range(K):
            m = sum(counts[0,i,y][k] for y in F)
            assert m == sum(counts[1,j,x][k] for x in B)
            captures.append(m)
            for a,size in ((i,len(F)),(j,len(B))):
                r = R[a][k]
                rhs = C*((1+D)*r+2*L*N)
                assert (m*n)**h * N*r <= (size*N)**h * rhs
                stats["capture_bounds"] += 1
                if rhs < N*r:
                    stats["factor_below_one"] += 1
                    if m:
                        stats["positive_below_one"] += 1
        assert sum(captures) >= total-miss
        k = max(range(K), key=captures.__getitem__)
        assert 2*K*captures[k] >= total
        assert R[i][j] <= R[i][k]*R[j][k]
        if terminal:
            assert max(R[i][k],R[j][k]) <= cap and R[i][j] <= cap**2
        stats["retained_pairs"] += 1
    return dict(name=name, n=n, coefficients=c, K=K, gamma=str(gamma), retained=keep,
                D=D,E=E,threshold=terminal, max_reduced_ratio=maxR,
                common_step=common,split_classes=splits,**stats)


def digits(k):
    return tuple(sorted(sum(bit*4**i for i,bit in enumerate(bits))
                        for bits in product((0,1),repeat=k)))


def main():
    rows = []
    A = digits(7)
    N = len(A)**2
    rows.append(check("one extra point", A,(1,2),
                      [(0,2,N//2+1),(1,4,N//4),(3,4,N//4)],Fraction(1,4)))
    A = digits(9)
    N,lo = len(A)**2,-max(A)
    P = [(lo+d//2-1,d,N//d) for d in (2,4,8,16)] + [(lo+15,16,N//16)]
    rows.append(check("five residue classes",A,(-1,2),P,Fraction(1,16)))
    n = 576
    m = n*(n-1)//2
    lo = -(n-1)**2
    rows.append(check("collisions and a missing midpoint",range(n),(1,1-n),
                      [(lo,1,m),(lo+m+1,1,m)],Fraction(49,100)))
    rows.append(check("equal negative coefficients",(0,1,3),(-1,-1),
                      [(-6,2,4),(-3,2,2)],Fraction(2,9)))
    rows.append(check("three summands",(0,1),(1,1,4),
                      [(0,1,3),(4,1,3)],Fraction(3,8)))
    rows.append(check("short overlapping AP",digits(5),(1,2),
                      [(0,2,512),(1,2,512),(0,11,2)],Fraction(1,4)))
    assert sum(x["threshold"] for x in rows) >= 3
    assert rows[1]["positive_below_one"] > 0
    print(dumps(rows,indent=2))


if __name__ == "__main__":
    main()
