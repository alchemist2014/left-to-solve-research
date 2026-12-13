"""Finite arithmetic checks for the two exclusive primes. Python 3.9+."""
from collections import Counter, defaultdict
from itertools import product
from json import dumps
from math import gcd, isqrt, lcm, prod

# Each pair is (p,a,U,q,b,V), with P=p^a U and Q=q^b V.
EXAMPLES = [(2,1,1,3,1,1), (3,1,2,5,1,1), (3,1,2,7,1,1),
            (3,1,2,5,1,2), (2,1,5,3,1,5), (7,1,4,11,1,2),
            (2,3,35,3,2,55), (5,2,18,7,3,12), (2,2,3,5,3,7),
            (5,1,4,7,1,2)]


def mul(F,G):
    H = Counter()
    for (i,j),x in F.items():
        for (u,v),y in G.items():
            H[i+u,j+v] += x*y
    return Counter({k:v for k,v in H.items() if v})


def operators():
    stats = Counter()
    bases = [(p**a*U,q**b*V) for p,a,U,q,b,V in EXAMPLES]+[(2,2),(2,4),(8,4)]
    for r,s in product(range(2,5),repeat=2):
        grid = list(product(range(r),range(s)))
        for P,Q in bases:
            Z = [P**i*Q**j for i,j in grid]
            rem = Counter(Z+[P**r*x for x in Z])
            rem.subtract(P*x for x in Z)
            assert min(rem.values()) >= 0
            stats["dilation_matches"] += 1
        # Positive coordinates in the operator keys denote backward shifts.
        A = Counter((-i,-j) for i,j in grid)
        B = Counter(grid[1:])
        term = Counter({(0,0):1})
        E = Counter()
        for degree in range(5):
            for (i,j),v in term.items():
                E[i+r-1,j+s-1] += (-1)**degree*v
            term = mul(term,B)
            if degree%2 == 0:
                assert mul(E,A) == Counter({(0,0):1})+term
                stats["operator_identities"] += 1
    return stats


def saturation():
    stats = Counter()
    for p,a,U,q,b,V in EXAMPLES:
        P,Q = p**a*U,q**b*V
        assert gcd(U*V,p*q) == 1
        divisors = [(i,j,P**i*Q**j) for i,j in product(range(16),repeat=2)]
        for L,i,j in product(range(4),range(-4,6),range(-4,6)):
            T = L+max(0,(i+a-1)//a)
            S = L+max(0,(j+b-1)//b)
            num = p**max(0,i)*q**max(0,j)*U**T*V**S
            den = p**max(0,-i)*q**max(0,-j)
            for n in sorted({1,-1,U*V,-U*V,p*q+1}):
                for u,v,z in divisors:
                    d = den*z//gcd(num*n,den*z)
                    X,Y = max(0,a*u-i),max(0,b*v-j)
                    if max(X,Y)>L:
                        assert d%p**(L+1)==0 or d%q**(L+1)==0
                    else:
                        assert u<=T and v<=S and d==p**X*q**Y
                        stats["inside_cutoff"] += 1
                    stats["terms"] += 1
    # Without the cofactor, x/(PQ)=15/30 has denominator 2 instead of 1.
    assert 30//gcd(15,30)==2 and 30//gcd(30,30)==1
    return stats


def mixed(N,W,p,q,D):
    # All translates on the finite circle, by checking each occupied coset.
    Z = Counter()
    for t,value in W.items():
        Z[t*D%N] += value
    for h in {z%(N//(p*q)) for z in Z}:
        for i,j in product(range(p),range(q)):
            x,y = i*(N//p),j*(N//q)
            assert Z[(h+x+y)%N]+Z[h] == Z[(h+x)%N]+Z[(h+y)%N]


def masses(N,W,p,q,A,B,A2,B2):
    h = gcd(A//p,B//q)
    assert gcd(h,p*q)==1 and all(N%t==0 for t in (p*q,h))
    assert gcd(A*q,p*B)==p*q*h
    for D in (1,A,B):
        mixed(N,W,p,q,D)
    return tuple(sum(w for z,w in W.items() if (z*t)%N==0)
                 for t in (1,p,q,p*q,A,B,A*q,p*B,A*B,A2,B2,h,p*h,q*h,p*q*h))


def verify(row,p,q,stats,targets=None):
    m,mp,mq,mpq,a,b,aq,pb,ab,aa,bb,z,x,y,xyz = row
    u,v = p-1,q-1
    assert mpq==q*mp+p*mq-p*q*m
    assert xyz==q*x+p*y-p*q*z <= q*a+p*b-p*q*m
    assert aq+pb <= ab+xyz
    assert u*(q*a-aq)<=v*(aa-a) and v*(p*b-pb)<=u*(bb-b)
    assert v*a+u*b >= (u*v+v+u)*m
    assert u*v*ab+v*v*aa+u*u*bb >= u*v*p*q*m+v*v*a+u*u*b
    stats["measures"] += 1
    stats["smaller_overlap_bound_fails"] += aq+pb>ab+mpq
    if targets is not None and m:
        X,Y,D,P,Q = targets
        stats["positive_origin_growth_checks"] += 1
        assert (D*b>=Y*m or D*D*ab>=X*Y*m or D*D*aa>=X*X*m or D*D*bb>=Y*Y*m)
        stats["both_single_moves_below_roots"] += a*a<P*m*m and b*b<Q*m*m


def grids(p,q,h,largest):
    # All bounded nonnegative integer arrays on Z/(pqh) with zero mixed
    # modes locally at 1, A=ph and B=qh. First enumerate cosets of order pq.
    N,A,B = p*q*h,p*h,q*h
    cells = list(product(range(p),range(q)))
    tiles = []
    for axes in product(range(largest+1),repeat=p+q-1):
        col = axes[:p]
        row = (axes[0],)+axes[p:]
        t = tuple(col[i]+row[j]-row[0] for i,j in cells)
        if all(0<=x<=largest for x in t):
            # Projected distributions must be uniform on q and p points.
            signature = tuple(x-row[0] for x in col[1:]+row[1:])
            tiles.append((signature,t))
    def halves(count):
        buckets = defaultdict(list)
        for selection in product(tiles,repeat=count):
            key = tuple(map(sum,zip(*(z for z,t in selection))))
            buckets[key].append([t for z,t in selection])
        return buckets
    left,right = halves(h//2),halves(h-h//2)
    stats = Counter()
    for sig,LL in left.items():
        for L,R in product(LL,right.get(tuple(-x for x in sig),())):
            W = {(d*p*q+i*q*h+j*p*h)%N:w for d,t in enumerate(L+R)
                 for (i,j),w in zip(cells,t)}
            assert len(W)==N
            verify(masses(N,W,p,q,A,B,A*A,B*B),p,q,stats)
    return dict(primes=[p,q],h=h,largest=largest,coset_tiles=len(tiles),**stats)


def thresholds(P,Q,p,q):
    u,v = p-1,q-1
    D = 10**6
    X,Y = isqrt(P*D*D)+1,isqrt(Q*D*D)+1
    assert (X-1)**2<=P*D*D<X**2 and (Y-1)**2<=Q*D*D<Y**2
    one = (X-D)*v+(Y-D)*u < D*u*v
    if not one:
        assert (X-1-D)*v+(Y-1-D)*u >= D*u*v
    lhs = (p*q*u*v+v*(u*v+u+v))*D**2-(v-u)*u*Y*D
    rhs = u*v*X*Y+v*v*X**2+u*u*Y**2
    if lhs<=rhs:
        assert lhs+(v-u)*u*D <= u*v*(X-1)*(Y-1)+v*v*(X-1)**2+u*u*(Y-1)**2
    return one,(X,Y,D,P,Q) if lhs>rhs else None


def mixtures():
    rows = []
    for p,a,U,q,b,V in EXAMPLES:
        if a!=1 or b!=1:
            continue
        A,B = p*U,q*V
        h = gcd(U,V)
        one,targets = thresholds(A,B,p,q)
        N = lcm(p*p,q*q,h)
        generators = []
        for L,origin in [(p*p,0),(q*q,0),(p*q,0),(p*q,N//h)]:
            W = {(origin+j*(N//L))%N:1 for j in range(L)}
            generators.append(masses(N,W,p,q,A,B,A*A,B*B))
        stats = Counter()
        for weights in product(range(5),repeat=4):
            row = [sum(x*y for x,y in zip(w,weights)) for w in zip(*generators)]
            verify(row,p,q,stats,targets)
        if (A,B)==(6,5):
            row = tuple(7*x+3*y for x,y in zip(*generators[:2]))
            assert (row[0],row[4],row[5],row[9],row[10])==(10,24,22,66,82)
            verify(row,p,q,stats,targets)
        rows.append(dict(P=A,Q=B,p=p,q=q,one_step=one,two_step=bool(targets),**stats))
    return rows


def chain(p,a,U,r,maxden):
    # Select consecutive representatives 0,...,a-1 in each period ar.
    J = a*maxden.bit_length()
    out = []
    for k in range(J+1):
        i = r*a*(k//a)+k%a
        out.append(p**i*U**((i+a-1)//a))
    assert all(y%(p*x)==0 for x,y in zip(out,out[1:]))
    assert all(out[k+a]==out[k]*(p**a*U)**r for k in range(J+1-a))
    # Multiply weights and their entire tail at J by (p-1)p^J.
    weights = [(p-1)*p**(J-k) for k in range(J)]+[p]
    return out,weights,(p-1)*p**J


def first(n,A,p,weights):
    i = next(j for j,d in enumerate(A) if d%n==0)
    k = next(j for j,d in enumerate(A) if p*d%n==0)
    assert k in (i,i-1)
    v = p*sum(weights[i:])-sum(weights[k:])
    assert v>=0
    return v


def coefficients(p,a,U,q,b,V,r,s):
    P,Q = p**a*U,q**b*V
    coprime = gcd(P,Q)==1
    limit = 128
    A,G,H = chain(p,a,U,r,limit)
    B,J,K = chain(q,b,V,s,limit)
    grid = []
    for k,l in product(range(len(A)),range(len(B))):
        if coprime:
            assert gcd(A[k],B[l])==1
        scale = P**(r*b*k)*Q**(s*a*l)
        grid.append((scale,G[k]*J[l],A[k]*B[l]))
    grid.sort()
    cuts = [2**(t*a*b) for t in (0,2,4,6,8,10,12)]
    assert min(P**(r*b*(len(A)-1)),Q**(s*a*(len(B)-1))) > cuts[-1]
    stats = Counter()
    example = None
    for n in range(1,limit+1):
        # Dependence on each index stabilizes once the n-part supported
        # on that axis divides it. All later geometric terms are collapsed.
        x = gcd(n,P**n.bit_length())
        y = gcd(n,Q**n.bit_length())
        assert A[-1]%x==0 and B[-1]%y==0
        whole = 0
        prefixes = []
        mass = 0
        for scale,w,D in grid:
            while len(prefixes)<len(cuts) and scale>cuts[len(prefixes)]:
                prefixes.append((whole,mass))
            z = p*q*(D%n==0)-q*((p*D)%n==0)-p*((q*D)%n==0)+((p*q*D)%n==0)
            whole += w*z
            mass += w
        assert mass == sum(G)*sum(J) and len(prefixes)==len(cuts)
        if coprime:
            expected = first(x,A,p,G)*first(y,B,q,J) if n==x*y else 0
            assert whole==expected>=0
        stats["centers"] += 1
        stats["negative_infinite"] += whole<0
        stats["positive_infinite"] += whole>0
        if (P,Q,r,s,n)==(20,14,2,2,70):
            assert whole==-H*K
            example = -1
        for partial,seen in prefixes:
            assert abs(whole-partial) <= (p+1)*(q+1)*(mass-seen)
            stats["triangle_checks"] += 1
            stats["negative_truncations"] += partial<0
    return dict(P=P,Q=Q,p=p,q=q,r=r,s=s,coprime=coprime,at_1_over_70=example,**stats)


def valuation(x,t):
    h = 0
    while x%t==0:
        h += 1
        x //= t
    return h


def taper_faces(d,J,W,num,den,power):
    # Every integer deficit, up to the two constant tails. The list of
    # increments has one entry per independent direction of the face.
    count = 0
    taper = {z:min(W,max(0,W-z))**power for z in range(-J*d-1,W+J*d+2)}
    for h in range(1,d+1):
        for jumps in product(range(J+1),repeat=h):
            terms = [(sum(i*j for i,j in zip(bits,jumps)),
                      (-den)**sum(bits)*num**(h-sum(bits)))
                     for bits in product(range(2),repeat=h)]
            for z in range(-J*h-1,W+2):
                assert sum(c*taper[z+i] for i,c in terms) >= 0
                count += 1
    return dict(d=d,J=J,W=W,tilt=[num,den],power=power,faces=count)


def smoothing(P,Q,p,q,shared,power):
    m = len(shared)
    J = 2*max(valuation(x,t) for x in (P,Q) for t in shared)
    W = (256 if power==1 else 4*33**2)*J
    assert all(gcd(t,p*q)==1 for t in shared)
    assert prod(t**min(valuation(P,t),valuation(Q,t)) for t in shared)==gcd(P,Q)
    centers = sorted(set(range(1,129)) | {p*q*t for t in shared} |
                     {p*q*prod(shared),p*q*prod(shared)**2})
    K = max(centers).bit_length()
    A,B = [x**2 for x in (P,Q)]
    tilt,den = 17**m,16**m
    assert tilt<p*den and tilt<q*den

    def weights(b):
        # Common denominator includes the whole geometric tail from K.
        return [tilt**k*b**(K-k)*(b-tilt) for k in range(K)]+[tilt**K*b], b**K*(b-tilt)
    X,H = weights(p*den)
    Y,L = weights(q*den)
    assert sum(X)*(p*den-tilt)==p*den*H and sum(Y)*(q*den-tilt)==q*den*L
    stats = Counter()
    special = None
    for n in centers:
        stripped = n//prod(t**valuation(n,t) for t in shared)
        def covered(d):
            # Count enlargements whose denominator is a multiple of n.
            e = n//gcd(n,d)
            answer = 1
            for t in shared:
                a = valuation(e,t)
                answer *= max(0,W-a)
                e //= t**a
            return answer**power if e==1 else 0
        total = 0
        last = [0]*(K+1)
        for k in range(K+1):
            row = []
            for l in range(K+1):
                D = A**k*B**l
                count = prod(max(0,W-max(0,valuation(n,t)-valuation(D,t))) for t in shared)**power
                F = count*tilt**(k+l)*den**(2*K-k-l)
                assert F-last[l] >= (row[-1]-last[l-1] if l else 0)
                row.append(F)
                unit = (p*q*covered(D)-q*covered(p*D)-p*covered(q*D)+covered(p*q*D))
                plain = (p*q*(D%stripped==0)-q*(p*D%stripped==0)-
                         p*(q*D%stripped==0)+(p*q*D%stripped==0))
                assert unit == count*plain
                total += X[k]*Y[l]*unit
                stats["mixed_differences"] += 1
            last = row
        assert total>=0
        stats["centers"] += 1
        stats["positive_infinite"] += total>0
        if (P,Q,n)==(20,14,70):
            # Only the origin incurs the deficit 1-psi(1).
            assert total*63*95 == H*L*(5*7*W**power-63*95*(W**power-(W-1)**power))
            assert 5*7*W > 63*95 and 5*7*2 < 63*95
            num0,den0 = total,H*L*W**power
            g = gcd(num0,den0)
            special = [num0//g,den0//g]
    return dict(P=P,Q=Q,p=p,q=q,shared=shared,W=W,power=power,at_1_over_70=special,
                threshold_after_tilt=max(P*tilt**2-p**2*den**2,Q*tilt**2-q**2*den**2)<0,
                **stats)


def three_axes():
    bases = (26000,9504,34425)
    tracked = (13,11,17)
    other = (2,3,5)
    outside = [(4,0,3),(5,3,0),(0,4,2)]
    for P,p,row in zip(bases,tracked,outside):
        assert P == p*prod(t**j for t,j in zip(other,row))
        assert P < p**4
    assert all(sum(j>0 for j in col)==2 for col in zip(*outside))
    values = []
    for e in product(range(2),repeat=3):
        x = prod(P**i for P,i in zip(bases,e))
        assert tuple(valuation(x,p) for p in tracked)==e
        for t,col in zip(other,zip(*outside)):
            assert valuation(prod(bases)//x,t)==sum(c*(1-i) for c,i in zip(col,e))
        values.append(x)
    assert len(set(values))==8 and max(values)==prod(bases)
    return dict(bases=bases,primes=tracked,thresholds=[p**4 for p in tracked],
                subset_products=sorted(values))


if __name__ == "__main__":
    selected = [EXAMPLES[i] for i in (0,1,2,5,8,9)]
    print(dumps(dict(operators=operators(),saturation=saturation(),
                     local_grids=[grids(2,3,5,1),grids(3,5,2,2)],
                     mixtures=mixtures(),coefficients=[coefficients(*pair,r,s)
                     for pair in selected for r,s in ((2,2),(3,2))],
                     taper_faces=[taper_faces(2,4,1024,17,16,1),
                                  taper_faces(2,4,17424,17,16,2),
                                  taper_faces(3,2,486,2,1,3),
                                  taper_faces(4,1,1296,2,1,4)],
                     smoothing=[smoothing(*args,power) for power in (1,2) for args in
                                [(20,14,5,7,[2]),(28,22,7,11,[2]),
                                 (6,10,3,5,[2]),(138,1908,23,53,[2,3])]],
                     three_axes=three_axes()),indent=2))
