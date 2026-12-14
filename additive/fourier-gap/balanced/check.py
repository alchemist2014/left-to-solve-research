"""Integer checks of autocorrelations, grouping and residue estimates."""
from collections import Counter
from itertools import product
from math import gcd
import json


def differences(A):
    r = Counter(x-y for x in A for y in A)
    N = len(A)**2
    D = N-len(r)
    assert D == sum(x-1 for x in r.values()) and sum(r.values()) == N
    return r, N, D


def triangle(r,d,R,t):
    # R times the normalized triangular convolution.
    return sum((R-abs(k))*r[t+k*d] for k in range(1-R,R))


def split(R,s,m):
    groups = {}
    for i in range(R):
        groups.setdefault((i//s,i%m),[]).append(i)
    assert len(groups) <= m*((R+s-1)//s)
    coeff = Counter(j-i for g in groups.values() for i in g for j in g)
    assert coeff[0] == R and all(k%m == 0 and abs(k)<s for k in coeff)
    return len(groups), list(coeff.items())


def centered(R,m,length):
    assert 2<=length and m*(length-1)<=2*R
    c = (length+1)//2
    count, coeff = split(R,m*c,m)
    assert c*count <= R+m*(c-1)
    assert length*count <= 4*R
    assert all(abs(k)<=m*(c-1) for k,z in coeff)
    return count,coeff


def all_centers(r,d,R,D,G,out):
    # The second central point is used for even length.
    for m in range(1,2*R+1):
        for length in range(2,2+2*R//m):
            groups,coeff = centered(R,m,length)
            for y,u in G.items():
                E = sum(not r[y+(i-length//2)*m*d] for i in range(length))
                Q = sum(c*(r[k*d]-r[y+k*d]) for k,c in coeff)
                assert 0 <= Q <= R*(D+E)
                assert G[0]-u <= groups*Q
                assert length*(G[0]-u) <= 4*R*R*(D+E)
                out['midpoint_bounds'] += 1


def brute():
    out = Counter()
    for mask in product(range(2),repeat=6):
        A = [0]+[i+1 for i,x in enumerate(mask) if x]
        r,N,D = differences(A)
        a = max(A)
        out['sets'] += 1
        for d,R in product(range(1,4),range(1,6)):
            reach = a+(R-1)*d
            F = Counter(x+i*d for x in A for i in range(R))
            G = {t:triangle(r,d,R,t) for t in range(-reach-1,reach+2)}
            assert sum(G.values()) == N*R*R and G[0] <= R*(R+D)
            excess = sum((R-abs(k))*abs(r[k*d]-1) for k in range(1-R,R))
            assert excess <= R*R-G[0]+2*R*D
            for t,u in G.items():
                assert u == sum(v*F[x+t] for x,v in F.items())
                assert 0 <= u <= G[0]
                out['triangle_centers'] += 1
            all_centers(r,d,R,D,G,out)
            # A length 4R progression at every start that meets [−a,a].
            for b in range(-a-(4*R-1)*d,a+1):
                E = sum(not r[b+i*d] for i in range(4*R))
                assert G[0] >= R*(R-E) and excess <= R*(E+2*D)
                for i in range(R-1,3*R+1):
                    assert G.get(b+i*d,0) >= R*(R-E)
                for k in range(2*R+2):
                    z = G[0]-G.get(k*d,0)
                    assert z <= 4*R*(D+E)
                    for j in (2,3,4):
                        assert G[0]-G.get(j*k*d,0) <= j*j*z
                        out['telescoping'] += 1
                out['progressions'] += 1
            for m in range(1,7):
                b = R%m
                base = sum(R-abs(k) for k in range(1-R,R) if k%m==0)
                assert m*base-R*R == b*(m-b)
                central = sum((R-abs(k))*r[k*d] for k in range(1-R,R) if k%m==0)
                budget = m*central-G[0]
                assert 0 <= budget <= b*(m-b)+(m-1)*excess
                partitions = [split(R,s,m) for s in range(1,R+1)]
                for t,u in G.items():
                    parts = [0]*m
                    for k in range(1-R,R):
                        parts[k%m] += (R-abs(k))*r[t+k*d]
                    assert sum(parts)==u
                    for part in parts:
                        assert abs(m*part-u) <= budget
                        out['residue_bounds'] += 1
                    for s,(count,coeff) in enumerate(partitions,1):
                        E = sum(not r[t+k*d] for k in range(1-s,s) if k%m==0)
                        Q = sum(c*(r[k*d]-r[t+k*d]) for k,c in coeff)
                        assert 0 <= Q <= R*(D+E)
                        assert G[0]-u <= count*Q
                        assert G[0]-u <= m*((R+s-1)//s)*R*(D+E)
                        out['grouped_bounds'] += 1
                        if count>1 and m>1 and s<R:
                            out['nontrivial_partitions'] += 1
    return out


def example(p):
    # Search small integer recurrences for a useful large example.
    # Only the direct difference check is needed for validity.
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


def large():
    M,A,a,b = example(127)
    r,N,D = differences(A)
    assert D==127 and len(A)==128 and N==16384
    # This is an ordinary integer difference set after selecting
    # representatives. Modular wraps are not counted in r.
    R = 512
    reach = max(A)+R
    G = {-reach:0}
    left = right = 0
    for t in range(-reach,reach):
        right += r[t+R]-r[t]
        left += r[t]-r[t-R]
        G[t+1] = G[t]+right-left
        assert abs(G[t+1]-G[t]) <= R+D
    assert sum(G.values())==N*R*R and max(G.values())==G[0]
    t = next(u for u in range(reach) if 2*G[u]<=R*R)
    assert t>0 and 0 <= R*R-2*G[t] < 2*(R+D)
    assert all(G[x]==triangle(r,1,R,x) for x in (0,t-1,t,t+1))
    # An AP of length 4R centered at zero. Charge only its actual
    # missing values by taking U=S union this progression.
    E = sum(not r[u] for u in range(-2*R,2*R))
    for k in range(-R,R+1):
        assert G[0]-G[k] <= 4*R*(D+E)
        assert (G[t+k]-G[t])**2 <= 2*G[0]*(G[0]-G[k])
    assert sum(bool(r[t+k]) for k in range(-R,R+1))*R >= G[t]-R*D

    # For every spacing pick a longest occupied run in this window.
    best = (0,0,0)
    runs = lost = 0
    for m in range(1,2*R+1):
        ends = {}
        for x in range(t-R,t+R+1):
            if r[x]:
                ends[x] = 1+ends.get(x-m,0)
        length,end = max((n,x) for x,n in ends.items())
        if length<2:
            continue
        start = end-(length-1)*m
        y = start+(length//2)*m
        assert all(r[start+i*m] for i in range(length))
        c = (length+1)//2
        # Compute coefficients via chunk sizes for this larger test.
        sizes = []
        for u in range(min(m,R)):
            n = len(range(u,R,m))
            full, rem = divmod(n,c)
            sizes.extend([c]*full)
            if rem:
                sizes.append(rem)
        assert sum(sizes)==R and length*len(sizes)<=4*R
        Q = 0
        for l,num in Counter(sizes).items():
            Q += num*sum((l-abs(i))*(r[i*m]-r[y+i*m]) for i in range(1-l,l))
        assert 0 <= Q <= R*D and G[0]-G[y] <= len(sizes)*Q
        assert length*(G[0]-G[y]) <= 4*R*R*D
        lost += int(G[0]-G[y] > R*D)
        runs += 1
        best = max(best,(length,m,start))
    assert lost > 0

    # Direct checks at all 2R+1 centers of the transition window.
    excess = sum((R-abs(k))*abs(r[k]-1) for k in range(1-R,R))
    assert excess <= R*(2*D+E)
    checks = 0
    for m in (2,3,5,8,13,21,64):
        b0 = R%m
        bound = m*sum((R-abs(k))*r[k] for k in range(1-R,R) if k%m==0)-G[0]
        assert 0 <= bound <= b0*(m-b0)+(m-1)*excess
        for y in range(t-R,t+R+1):
            sums = [0]*m
            for k in range(1-R,R):
                sums[k%m] += (R-abs(k))*r[y+k]
            assert sum(sums) == G[y]
            assert all(abs(m*z-G[y])<=bound for z in sums)
            checks += m
    return dict(modulus=M, parameters=[a,b], marks=A, n=len(A), N=N, D=D,
                R=R, missing_in_central_AP=E, first_crossing=t,
                scaled_G_zero=G[0],scaled_G_crossing=G[t], longest_run_length_spacing_start=best,
                spacings_with_a_pair=runs, failures_without_group_factor=lost,residue_bounds=checks)


def balanced():
    from itertools import combinations_with_replacement
    from math import comb
    totals = Counter()
    for mask in product(range(2),repeat=6):
        A = [0]+[i+1 for i,x in enumerate(mask) if x]
        for half in ((1,1),(1,2),(1,2,2)):
            groups = Counter(half)
            V = 1
            grouped = Counter({0:1})
            for u,h in groups.items():
                V *= comb(len(A)+h-1,h)**2
                stage = Counter()
                for xs in combinations_with_replacement(A,h):
                    for base,n in grouped.items():
                        stage[base+u*sum(xs)] += n
                grouped = stage
            autocorr = Counter()
            for x,a in grouped.items():
                for y,b in grouped.items():
                    autocorr[x-y] += a*b
            assert sum(autocorr.values()) == V
            # Direct signed tuples. Canonical representatives satisfy
            # separate order conditions in equal-coefficient positions.
            weights = half+tuple(-v for v in half)
            canonical = Counter()
            S = set()
            equal = [i for i in range(1,len(weights)) if weights[i]==weights[i-1]]
            for v in product(A,repeat=len(weights)):
                z = sum(x*y for x,y in zip(weights,v))
                S.add(z)
                if all(v[i-1]<=v[i] for i in equal):
                    canonical[z] += 1
            assert canonical == autocorr and S == set(autocorr)
            D = V-len(S)
            assert D == sum(x-1 for x in autocorr.values())
            totals['forms'] += 1
            totals['ordered_tuples'] += len(A)**len(weights)
            totals['orbits'] += V
            for d in (1,2):
                R = 4
                G = {t:triangle(autocorr,d,R,t) for t in range(-8,9)}
                tmp = Counter()
                all_centers(autocorr,d,R,D,G,tmp)
                totals.update(tmp)
    # With a single +1 and a single -1, swapping 0 and 1 changes
    # the output. Identifying these two choices loses an image.
    assert 0-1 != 1-0
    assert {a-b for a,b in product((0,1),repeat=2)} != {
        a-b for a,b in combinations_with_replacement((0,1),2)}
    return totals


def vector(x,primes):
    assert x
    x = abs(x)
    val = 0
    for i,p in enumerate(primes):
        while x%p==0:
            x //= p
            val ^= 1<<i
    return val


def entropy(U,aps,primes,cnt):
    # Remove zero before using valuation bits. Test everything in
    # integer form by exponentiating entropy inequalities in base 2.
    S = U-{0}
    n = len(S)
    assert n
    a = Counter(vector(x,primes) for x in S)
    den = 1
    for w in a.values():
        den *= w**w
    lower = 0
    for i,p in enumerate(primes):
        bit = 1<<i
        flips = sum(abs(a[v]-a[v^bit]) for v in range(1<<len(primes)) if v&bit==0)
        moved = sum(p*x not in S for x in S)
        assert flips <= moved
        lower += n-flips
        cnt['flip_bounds'] += 1
    assert n**n >= (1<<lower)*den
    # Assign overlaps to the first AP. Conditional bit entropies
    # are bounded by summing the entropies of each separate bit.
    num = len(aps)**n
    div = 1
    rem = S.copy()
    for ap in aps:
        group = rem.intersection(ap)
        rem.difference_update(group)
        k = len(group)
        for i,p in enumerate(primes):
            b = sum(bool(vector(x,primes)&(1<<i)) for x in group)
            num *= k**k
            div *= b**b*(k-b)**(k-b)
            step = ap[1]-ap[0]
            # At least all but one residue mod p have the same parity
            # unless valuation is already constant across the AP.
            assert min(b,k-b) <= (len(ap)+p-1)//p
            cnt['class_bit_bounds'] += 1
    assert not rem and n**n*div <= num*den
    # Within each AP compare to the parity pattern of gcd(start,step).
    # Each subset of exceptional bits forces one index class modulo
    # the product of the chosen primes.
    from math import prod, comb
    centers = []
    for ap in aps:
        step = ap[1]-ap[0]
        base = vector(gcd(abs(ap[0]),step),primes)
        centers.append(base)
        bad = [(i,vector(x,primes)^base) for i,x in enumerate(ap) if x]
        for mask in range(1,1<<len(primes)):
            modulus = prod(p for i,p in enumerate(primes) if mask&(1<<i))
            chosen = [i for i,diff in bad if diff&mask==mask]
            assert len({i%modulus for i in chosen})<=1
            assert len(chosen) <= (len(ap)+modulus-1)//modulus
            cnt['CRT_subsets'] += 1
    for radius in range(3):
        inside = {v for v in range(1<<len(primes)) if any(
            bin(v^b).count('1') <= radius for b in centers)}
        limit = len(aps)*sum(comb(len(primes),u) for u in range(radius+1))
        assert len(inside)<=limit
        hit = sum(a[v] for v in inside)
        assert n**n <= den*2**n * len(inside)**hit * (1<<len(primes))**(n-hit)
        cnt['ball_entropies'] += 1
    cnt['entropy_pairs'] += 1


def dilations():
    counts = Counter()
    primes = (2,3,5,7,11)
    for mask in product(range(2),repeat=6):
        A = [0]+[i+1 for i,x in enumerate(mask) if x]
        r,N,D = differences(A)
        for p in (2,3,5):
            for L in range(6*p,9*p+1):
                aps = [list(range(-(L//2),L-L//2)),
                       [1+3*(i-L//2) for i in range(L-1)]]
                U = set().union(*aps)
                E = len(U.symmetric_difference(r))
                B = D+E
                assert B>=1
                entropy(U,aps,primes,counts)
                for ap in aps:
                    l = len(ap)
                    if l<6*p:
                        assert l<=3*p*p*B
                        counts['short'] += 1
                        continue
                    d = ap[1]-ap[0]
                    w = l//(3*p)
                    R = p*w
                    T = triangle(r,d,R,0)
                    def multiples(t):
                        return sum((R-abs(k))*r[t+k*d] for k in range(p-R,R,p))
                    H0 = p*multiples(0)-T
                    assert T>=R*(R-E) and 0<=H0<=R*(p*D+E)
                    for y in ap:
                        val = triangle(r,d,R,p*y)
                        assert T-val <= 9*p*p*R*B
                        assert abs(p*multiples(p*y)-val) <= H0
                        counts['scaled_centers'] += 1
                    chunks = [ap[i:i+w] for i in range(0,l,w)]
                    assert len(chunks)<=5*p
                    for v in chunks:
                        y = v[len(v)//2]
                        loss = sum((R-abs(k)) for k in range(p-R,R,p) if p*y+k*d not in U)
                        assert loss <= (9*p+2)*R*B
                        assert R*sum(p*z not in U for z in v) <= 2*loss
                        counts['chunks'] += 1
                    assert sum(p*z not in U for z in ap) <= 100*p*p*B
                    counts['long'] += 1
                assert sum(p*z not in U for z in U) <= 100*p*p*len(aps)*B
                counts['unions'] += 1
    return counts


if __name__ == '__main__':
    print(json.dumps(dict(small=brute(),balanced=balanced(),dilation=dilations(),large=large()),indent=2))
