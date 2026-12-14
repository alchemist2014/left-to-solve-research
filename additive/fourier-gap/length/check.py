from collections import Counter
from itertools import product, combinations
from math import isqrt, gcd, prod, factorial
import json


def seed(p):
    # Check all nonzero differences directly after obtaining candidates.
    M = p*p+p+1
    for a,b in product(range(1,10),repeat=2):
        A = []
        x,y,z = 1,0,0
        for t in range(M):
            if z==0:
                A.append(t)
            x,y,z = y,z,(a*x+b*y)%p
        if len(A)==p+1 and y==z==0:
            counts = Counter((v-w)%M for v in A for w in A if v!=w)
            if len(counts)==M-1 and set(counts.values())=={1}:
                return M,A,a,b
    raise AssertionError(p)


def cut(M,A,L):
    # For each length j <= L locate the unique directed arc ending
    # at v = u+j mod M. Cutting just before a point of (u,v] loses j.
    event = [0]*(M+1)
    for u in A:
        for v in A:
            d=(v-u)%M
            if not 0<d<=L:
                continue
            if v<=u:
                event[0] += 1
            event[u+1] += 1
            event[v+1] -= 1
    best = (M,0)
    total = current = 0
    for c in range(M):
        current += event[c]
        total += current
        best = min(best,(current,c))
    assert 2*total == L*(L+1)
    minimum,c = best
    S = sorted((v-c)%M for v in A)
    actual = {x-y for x in S for y in S if x>y}
    holes = [k for k in range(1,L+1) if k not in actual]
    assert len(actual) == M//2 and len(holes)==minimum
    assert 2*M*minimum<=L*(L+1)
    return S,holes,c


def numeric(n,L,initial):
    # Test both the stated quadratic inequality and its strengthened
    # finite form. Track the largest fraction of total mass forced.
    B = n-1
    c = 1 if initial else 4
    best = (0,1,0,0)
    best_plus = (0,1,0,0)
    hits = 0
    for R in range(1,L//(1 if initial else 2)+1):
        Q = L-(1 if initial else 2)*R+1
        den = R*n*n
        j = isqrt((R-1)//(c*B))
        p = isqrt((R+B-1)//(c*B))
        num = 2*Q*sum(R-c*B*i*i for i in range(1,j+1))
        plus = R+2*Q*sum(R+B-c*B*i*i for i in range(1,p+1))
        assert 0<=num<=plus<=den
        hits += int(num>0)
        if num*best[1] > den*best[0]:
            best = (num,den,R,Q)
        if plus*best_plus[1] > den*best_plus[0]:
            best_plus = (plus,den,R,Q)
    return dict(radii=L//(1 if initial else 2),positive=hits,
                best_num_den_R_Q=best, best_plus_num_den_R_Q=best_plus)


def directly(r,n,a,d,L,R,initial,fast=False):
    # W=R G. The large cases use integer prefix moments. Small cases
    # independently sum the weighted translates for each queried center.
    B, c = n-1, 1 if initial else 4
    Q = L-(1 if initial else 2)*R+1
    assert R>=1 and Q>=1 and (not initial or a==1)
    assert all(r[k*d]==1 for k in range(a,a+L))
    if not initial:
        assert all(m==1 for z,m in r.items() if z)
    J = isqrt((R+B-1)//(c*B))
    def direct(i):
        return sum((R-abs(t))*r[(i+t)*d] for t in range(1-R,R))
    if fast:
        last = max(J*Q,a+L,Q)
        mass,moment = [0],[0]
        for k in range(-R,last+R+1):
            y = r[k*d]
            mass.append(mass[-1]+y)
            moment.append(moment[-1]+k*y)
        def W(i):
            l,t,u = i,i+R,i+2*R
            return ((R-i)*(mass[t]-mass[l])+moment[t]-moment[l]
                    +(R+i)*(mass[u]-mass[t])-moment[u]+moment[t])
        for i in {0,Q,J*Q,a,a+L-1}:
            assert W(i)==direct(i)
    else:
        W = direct
    o = W(0)
    assert R*R<=o<=R*(R+B)
    if initial:
        assert o==R*(R+B)
    else:
        assert all(W(k)==R*R for k in range(a+R-1,a+L-R+1))
    for k in range(1,Q+1):
        assert 0<=o-W(k)<=c*(o-R*R)
    tested = 0
    subtotal = o
    for j in range(1,J+1):
        for k in range((j-1)*Q+1,j*Q+1):
            w = W(k)
            assert 0<=o-w<=c*j*j*(o-R*R)
            assert w>=R*(R+B-c*B*j*j)
            tested += 1
            subtotal += 2*w
    assert subtotal <= R*R*n*n
    return dict(R=R,Q=Q,scaled_G0=o,shells=J,offsets=tested,
                scaled_subtotal=subtotal, scaled_total=R*R*n*n)


def interpolated(g,d,rows):
    # g contains integer numerators. Use unit intervals in each fiber.
    mass = Counter()
    norm = Counter()
    peak = Counter()
    for x,v in g.items():
        assert v>0
        u=x%d
        mass[u] += v
        norm[u] += v*v
        peak[u] = max(peak[u],v)
    s2,m3,e = Counter(),Counter(),Counter()
    starts = set(g)|{x-d for x in g}
    for x in starts:
        a,b = g[x],g[x+d]
        u=x%d
        s2[u] += a+b
        m3[u] += a*a+a*b+b*b
        e[u] += (a-b)**2
    for u in range(d):
        assert s2[u]==2*mass[u]
        assert 2*m3[u]+e[u]==6*norm[u]
        if mass[u]:
            assert e[u]>0 and 0<m3[u]<3*peak[u]*mass[u]
    assert sum(x*x for x in mass.values())<=sum(g.values())**2
    rows['residue_classes'] += d
    rows['empty_classes'] += d-len(mass)
    rows['segments'] += len(starts)
    return sum(norm.values()),sum(e.values())


def nash(A,r,d,L,initial,rows):
    B=len(A)-1
    g = Counter()
    if initial:
        # Unit mass parabola with denominator D, including both boundary jumps.
        D=L*(L+1)*(L+2)
        w = [0]+[6*i*(L+1-i) for i in range(1,L+1)]+[0]
        z = [b-a for a,b in zip(w,w[1:])]
        assert sum(w)==D and sum(z)==0 and sum(x*x for x in z)==12*D
        for i in range(1,L+1):
            for x in A:
                g[x+i*d] += w[i]
        assert sum(g.values())==D*len(A)
        norm,e = interpolated(g,d,rows)
        assert norm==D*D+B*sum(x*x for x in w)
        assert e==12*B*D
        rows['parabola'] += 1
    else:
        R=max(1,L//6)
        Q=L-2*R+1
        b = Counter(x+j*d for x in A for j in range(R))
        for x,y in b.items():
            for j in range(Q):
                g[x+j*d] += y
        assert sum(g.values())==Q*R*len(A)
        # g here is Q times the average. Check the first difference as
        # an identity of functions, including both support boundaries.
        support = set(g)|{x+d for x in g}|set(b)|{x+Q*d for x in b}
        assert all(g[x]-g[x-d]==b[x]-b[x-Q*d] for x in support)
        norm,e = interpolated(g,d,rows)
        W=[sum((R-abs(j))*r[(i+j)*d] for j in range(1-R,R))
           for i in range(Q+1)]
        assert all(0<=W[0]-y<=4*R*B for y in W)
        assert norm==Q*W[0]+2*sum((Q-i)*W[i] for i in range(1,Q))
        assert norm>=Q*Q*(W[0]-4*R*B)>=Q*Q*R*(R-5*B)
        assert e==2*(W[0]-W[Q])<=8*R*B
        rows['box_average'] += 1
        rows['length_at_least_six'] += int(L>=6)
        rows['telescope_points'] += len(support)


def paired(A,r,d,start,L,rows,edited=False):
    R=(L-1)//2
    if not R:
        rows['length_two_skipped'] += 1
        return
    y=start+R*d
    D=R*(R+1)*(R+2)
    excess=sum(m-1 for m in r.values())
    missing=sum(r[y+i*d]==0 for i in range(-R,R+1))
    B=excess+missing
    w=[0]+[6*i*(R+1-i) for i in range(1,R+1)]+[0]
    z=[b-a for a,b in zip(w,w[1:])]
    Z=sum(x*x for x in z)
    M=sum(abs(x) for x in z)
    if not edited:
        assert B==len(A)-1
    else:
        assert excess>len(A)-1 and missing>0
    assert Z==12*D and sum(z)==0 and sum(w)==D
    g,u=Counter(),Counter()
    for x in A:
        for i in range(1,R+1):
            g[x+i*d] += w[i]
        for i,a in enumerate(z,1):
            u[x+i*d] += abs(a)
    v=Counter({x:g[x]-g[x-d] for x in set(g)|{s+d for s in g}})
    h=Counter(g)
    for x,a in g.items():
        h[x+y] += a
    def corr(f,t):
        return sum(a*f[x-t] for x,a in f.items())
    assert corr(g,0)>=corr(g,y)>=D*D-missing*sum(x*x for x in w)
    assert corr(u,0)>=corr(u,y)
    norm,e=interpolated(h,d,rows)
    assert sum(h.values())==2*D*len(A)
    assert norm==2*(corr(g,0)+corr(g,y))>=4*corr(g,y)
    assert e==2*(corr(v,0)+corr(v,y))
    same=opposite=0
    for i,a in enumerate(z):
        for j,b in enumerate(z):
            if a*b>0:
                same += a*b*r[(j-i)*d]
            elif a*b<0:
                opposite -= a*b*r[y+(j-i)*d]
    assert 2*same<=M*M+2*excess*Z
    assert 2*opposite>=M*M-2*missing*Z
    assert e<=e+2*(corr(u,0)-corr(u,y))==4*(same-opposite)<=4*B*Z
    if not edited:
        assert corr(g,y)==D*D and corr(u,y)==M*M and corr(v,y)==0
        assert corr(u,0)+corr(v,0)<=M*M+2*B*Z
        assert norm>=4*D*D and e==2*corr(v,0)<=4*B*Z
    else:
        rows['excess']=excess
        rows['holes']=missing
    rows['paired'] += 1
    rows['translated'] += int(start!=d)
    rows['offset_not_divisible_by_step'] += int(start%d!=0)
    rows['nonconstant_weights'] += int(R>=3)


def small():
    rows = Counter()
    tests = Counter()
    pairs = Counter()
    for mask in product(range(2),repeat=10):
        A = [0]+[k+1 for k,w in enumerate(mask) if w]
        n = len(A)
        if n==1:
            continue
        rows['sets'] += 1
        r = Counter(x-y for x in A for y in A)
        sidon = len(r)==n*(n-1)+1
        rows['sidon_sets'] += int(sidon)
        for d in range(1,max(A)+1):
            for L in range(1,max(A)//d+1):
                if r[L*d]!=1:
                    break
                rows['initial_runs'] += 1
                rows['initial_non_sidon'] += int(not sidon)
                nash(A,r,d,L,True,tests)
                v = numeric(n,L,True)
                rows['initial_radii'] += v['radii']
                for R in range(1,L+1):
                    directly(r,n,1,d,L,R,True)
        if sidon:
            for start in range(1,max(A)+1):
                if not r[start]:
                    continue
                for d in range(1,max(A)-start+1):
                    for L in range(2,(max(A)-start)//d+2):
                        if not r[start+(L-1)*d]:
                            break
                        rows['positive_APs'] += 1
                        rows['translated_APs'] += int(start!=d)
                        nash(A,r,d,L,False,tests)
                        paired(A,r,d,start,L,pairs)
                        v = numeric(n,L,False)
                        rows['positive_radii'] += v['radii']
                        # Align d only for the k*d terms. The starting
                        # point need not be a multiple of d.
                        for R in range(1,L//2+1):
                            Q = L-2*R+1
                            W = lambda u: sum((R-abs(t))*r[u+t*d] for t in range(1-R,R))
                            o = W(0)
                            assert R*R<=o<=R*(R+n-1)
                            assert all(W(start+j*d)==R*R for j in range(R-1,L-R+1))
                            assert all(0<=o-W(j*d)<=4*(o-R*R) for j in range(1,Q+1))
    assert tests['parabola']==rows['initial_runs']
    assert tests['box_average']==rows['positive_APs']
    rows['nash']=tests
    assert pairs['paired']+pairs['length_two_skipped']==rows['positive_APs']
    rows['paired']=pairs
    return rows


def wider():
    # Exercise box radii >1, a non-unit stride, two occupied residues
    # and one empty residue. Place the extra mark above twice the span.
    M,A,a,b=seed(31)
    S,H,c=cut(M,A,144)
    A=[3*x for x in repair(S,H,144)]
    A.append(2*A[-1]+1)
    A=[x-19 for x in A]
    r=Counter(x-y for x in A for y in A)
    assert len(r)==len(A)*(len(A)-1)+1
    assert all(r[3*i]==1 for i in range(1,145))
    rows=Counter()
    nash(A,r,3,144,True,rows)
    nash(A,r,3,120,False,rows)  # 25 through 144, scaled by 3
    pairs=Counter()
    paired(A,r,3,75,120,pairs)
    paired(A,r,3,72,121,pairs)
    extra=Counter()
    C=A[:-2]+[A[-1],A[-1]+3]
    paired(C,Counter(x-y for x in C for y in C),3,72,121,extra,True)
    return dict(modulus=M,parameters=[a,b],cut=c,holes=H,n=len(A),nash=rows,
                paired=pairs,edited=extra)


def repair(S,H,L):
    result = list(S)
    for k in H:
        T = 2*result[-1]+L+1
        result.extend([T,T+k])
    return result


def inspect(A,a,L,initial,d,radii):
    # Transform by a nonunit step and translate the input. Build every
    # ordered difference, including those between the very large marks.
    values = [d*x-19 for x in A]
    r = Counter(x-y for x in values for y in values)
    n = len(A)
    assert sum(r.values())==n*n and r[0]==n
    sidon = len(r)==n*(n-1)+1
    assert all(r[k*d]==1 for k in range(a,a+L))
    result = numeric(n,L,initial)
    assert result['positive']>0
    Rset = sorted(set(radii+[result['best_num_den_R_Q'][2]]))
    details = [directly(r,n,a,d,L,R,initial,True) for R in Rset]
    return dict(n=n,sidon=sidon,first=a*d,step=d,L=L,initial=initial,
                ordered_pairs=n*n,summary=result,windows=details)


def large():
    M,A,a,b=seed(509)
    L=12200
    S,H,c=cut(M,A,L)
    assert c==157852 and H[:3]==[980,1052,1804] and len(H)==159
    B = repair(S,H,L)
    first = inspect(B,1,L,True,1,[512,9000,12200])
    assert first['sidon']
    C = repair(S,H[3:],L)
    shifted = inspect(C,1805,L-1804,False,7,[500,4000,5000])
    assert shifted['sidon']
    # Repeat a large gap outside the initial run to break Sidonicity.
    T = 3*B[-1]+1
    extras = inspect(B+[T,2*T,3*T],1,L,True,2,[9000])
    assert not extras['sidon']
    return dict(modulus=M,parameters=[a,b],cut=c,holes=H,initial=first,
                shifted=shifted,initial_non_sidon=extras)


def sieve():
    def parity(x,p):
        v = 0
        while x%p==0:
            v ^= 1
            x //= p
        return v
    rows = Counter()
    for K in range(1,9):
        h = (K+1)**2
        r = (h*h-1).bit_length()
        primes = [2,3,5,7,11,13,17,19,23,29,31,37,41][:r]
        assert len(primes)==r
        s = 1
        while factorial(s+1)<=h:
            s += 1
        for d in [1,2,3,6,35]:
            for a in [0,1,-8,-24,-d*(h//2),prod(primes)-d]:
                rows['chunks'] += 1
                g = gcd(a,d)
                S = {j:{p for p in primes if parity(abs(a+j*d),p)!=parity(g,p)}
                     for j in range(h) if a+j*d}
                for i,j in combinations(S,2):
                    both = S[i]&S[j]
                    assert (j-i)%prod(both)==0 and len(both)<=s
                    rows['pairs'] += 1
                for t in range(1,r+1):
                    bad = [v for v in S.values() if len(v)>=t]
                    m = len(bad)
                    square = sum(sum(p in v for v in bad)**2 for p in primes)
                    assert (m*t)**2<=r*square<=r*(m*r+m*(m-1)*s)
                    rows['thresholds'] += 1
                    if t*t>r*s and m:
                        assert m*(t*t-r*s)<=r*r
                        rows['positive_denominator_nonempty'] += 1
    return rows


if __name__ == '__main__':
    print(json.dumps(dict(small=small(),wider=wider(),large=large(),sieve=sieve()),indent=2))
