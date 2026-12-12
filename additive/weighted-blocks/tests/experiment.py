"""Exact finite checks for weighted sums of signed powers. Python standard library."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from math import gcd
import json

WIDTH = 8
CUTOFF = 4096
SPAN = 14


def subsets():
    for code in range(1 << WIDTH):
        yield (0,) + tuple(i+1 for i in range(WIDTH) if code >> i & 1)


def cover(E, p, wrap):
    """Partition by translates of E on Z/p or [0,p). Try every row over the first hole."""
    if p % len(E) or (not wrap and p <= E[-1]):
        return None
    if wrap and len({e % p for e in E}) != len(E):
        return None
    rows = [sum(1 << ((e + d) % p) for e in E) for d in range(p if wrap else p-E[-1])]
    full = (1 << p) - 1
    def search(mask):
        if mask == full:
            return ()
        rest = full ^ mask
        hole = (rest & -rest).bit_length() - 1
        for e in E:
            d = (hole - e) % p if wrap else hole - e
            if 0 <= d < len(rows) and not (mask & rows[d]):
                result = search(mask | rows[d])
                if result is not None:
                    return (d,) + result
        return None
    # A cyclic translation puts one complement mark at zero. An interval requires it.
    other = search(rows[0])
    return None if other is None else (0,) + tuple(sorted(other))


def first(E, wrap):
    for p in range(1, (1 << E[-1]) + 1):
        C = cover(E, p, wrap)
        if C is not None:
            return p, C
    return None


def automaton(E):
    """Independent binary-history test. Zero denotes the history before position zero."""
    m = E[-1]
    if m == 0:
        return 1, 1
    size = 1 << m
    mask = sum(1 << (e-1) for e in E[1:])
    nxt = {}
    for state in range(size):
        x = 1 - (mask & state).bit_count()
        if x >= 0:
            nxt[state] = (2*state + x) % size
    assert len(set(nxt.values())) == len(nxt)
    periods = {}
    for state in range(size):
        y = state
        for j in range(1, size+1):
            if y not in nxt:
                break
            y = nxt[y]
            if y == state:
                periods[state] = j
                break
        else:
            raise AssertionError('Noncyclic infinite orbit of a partial injection')
    return min(periods.values(), default=None), periods.get(0)


def exponent_coefficients(E, depth):
    # No binary restriction: keep going past any failing coefficient.
    c, f = [], []
    for j in range(depth+1):
        c.append(1 - sum(c[j-e] for e in E[1:] if e <= j))
        f.append(int(j==0) - sum(f[j-e] for e in E[1:] if e <= j))
    assert all(x == c[i] - (c[i-1] if i else 0) for i,x in enumerate(f))
    return c, f


def inverse(D):
    """Compute the divisor inverse of 1_D by pushing contributions along multiples."""
    assert D[0] == 1
    f = [0]*(CUTOFF+1)
    f[1] = 1
    for n in range(1,CUTOFF+1):
        if f[n]:
            for d in D[1:]:
                if n*d > CUTOFF:
                    break
                f[n*d] -= f[n]
    support = [i for i,x in enumerate(f) if x]
    return f, support


def power_checks(E, b, c, f):
    direct, chain = inverse(tuple(b**e for e in E))
    A = [0]*(CUTOFF+1)
    for d in chain:
        for m in range(d,CUTOFF+1,d):
            A[m] += direct[d]
    assert all(y%x == 0 for x,y in zip(chain,chain[1:]))
    for m in range(1,CUTOFF+1):
        y,j = m,0
        while y % b == 0:
            y //= b
            j += 1
        assert direct[m] == (f[j] if y == 1 else 0)
        assert A[m] == c[j]
    return int(all(x in (0,1) for x in A))


def other_bases():
    totals = Counter()
    for code in range(1, 1 << 9):
        D = (1,) + tuple(i+2 for i in range(9) if code >> i & 1)
        _, supp = inverse(D)
        chain = all(y%x == 0 for x,y in zip(supp,supp[1:]))
        powers = any(set(D) <= {b**j for j in range(4)} for b in range(2,11))
        assert chain == powers
        totals['support_chain' if chain else 'incomparable_pair'] += 1
    return dict(totals)


def digits(places,b):
    S = {0}
    for j in places:
        S = {x + d*b**j for x in S for d in range(b)}
    return S


def image(A, weights):
    # Construct the actual iterated sum; a collision at any stage forbids injectivity.
    Y = {0}
    for w in weights:
        prev = len(Y)
        Y = {y + w*a for y in Y for a in A}
        if len(Y) < prev*len(A):
            return None
    return Y


def max_overlap(S):
    """Maximum hits of any N-term integral progression in S, N=len(S)."""
    n = len(S)
    points = sorted(S)
    span = points[-1] - points[0]
    best = 1
    step = 1
    # To beat best we need best+1 hits and thus a span of at least best*step.
    while step*best <= span:
        classes = {}
        for x in points:
            classes.setdefault(x % step, []).append(x)
        for bucket in classes.values():
            start = 0
            for end,x in enumerate(bucket):
                while x-bucket[start] >= n*step:
                    start += 1
                best = max(best,end-start+1)
        step += 1
    return best


def min_ap_difference(S):
    """Optimize over arbitrary AP lengths via the score 2*hits-length."""
    points = sorted(S)
    span = points[-1] - points[0]
    best = step = 1
    while step*best <= span:
        prev = {}
        for x in points:
            r = x%step
            score = 1
            if r in prev:
                y,old = prev[r]
                score = max(score,old + 2 - (x-y)//step)
            prev[r] = x,score
            best = max(best,score)
        step += 1
    return len(S)-best


def digit_distances():
    counts = {}
    for b,width in ((2,9),(3,7),(4,5),(5,5),(6,4)):
        for mask in range(1 << width):
            F = [i for i in range(width) if mask >> i & 1]
            S = digits(F,b)
            longest = max(map(len,bin(mask)[2:].split('0')))
            assert min_ap_difference(S)==len(S)-b**longest
        counts[b] = dict(positions=width,sets=1<<width)
    return counts


def bounded_unions():
    """Best simultaneous disjoint scores for one, two or three common-step APs."""
    tests = 0
    for b,width in ((2,6),(3,4),(4,3)):
        for mask in range(1 << width):
            F = [i for i in range(width) if mask >> i & 1]
            S = digits(F,b)
            longest = max(map(len,bin(mask)[2:].split('0')))
            best = [min(k,len(S)) for k in range(4)]
            for d in range(1,max(S)+1):
                # Sort by residue then value. A run cannot change residue.
                P = sorted(S,key=lambda x: (x%d,x))
                opt = [[0]*4]
                for j,x in enumerate(P):
                    row = opt[-1].copy()
                    for i in range(j,-1,-1):
                        if (x-P[i])%d:
                            break
                        score = 2*(j-i+1)-1-(x-P[i])//d
                        for k in range(1,4):
                            row[k] = max(row[k],opt[i][k-1]+score)
                    opt.append(row)
                best = list(map(max,best,opt[-1]))
            assert best == [min(len(S),k*b**longest) for k in range(4)]
            tests += 1
    return tests


def digit_trial(E,p,C,b,t):
    h = len(E)
    D = sorted(d+i*p for d in C for i in range(t))
    places = {e+d for e in E for d in D}
    assert len(places)==p*t==h*len(D)
    A = digits(D,b)
    base = digits(places,b)
    L = max((j+1 for j in range(p*t) if j not in places), default=0)
    step = b**L
    width = b**(p*t-L)
    assert len(base) == len(A)**h
    starts = [x for x in base if x-step not in base]
    assert len(starts)==step
    assert len(base)==width*len(starts)
    assert all(x+step*width not in base for x in starts)
    ap = max(base)+1==len(base)
    assert ap == (L==0)
    # Validate every sign pattern directly, including the full ordered input count.
    for sig in product((-1,1),repeat=h):
        W = tuple(s*b**e for s,e in zip(sig,E))
        S = image(A,W)
        assert S is not None and len(S)==len(A)**h
        z = max(A)*sum(w for w in W if w < 0)
        assert {x-z for x in S}==base
    row = dict(E=list(E),b=b,t=t,n=len(A),size=len(base),signs=2**h,
                step=step,blocks=len(starts),block_length=width,interval=ap)
    if E == (0,1,5):
        row["max_equal_length_ap_overlap"] = max_overlap(base)
        assert row["max_equal_length_ap_overlap"] == len(base) // b
        row["min_arbitrary_ap_difference"] = min_ap_difference(base)
        assert row["min_arbitrary_ap_difference"] == len(base) - max(b**2, len(base)//b**3)
    return row


def finite_search(results,b):
    """All primitive min-zero sets of span at most SPAN and size at least two."""
    checks = hits = candidates = 0
    successes = set()
    for E, (_,line) in results.items():
        if len(E)==1:
            continue
        weights = [b**e for e in E]
        for n in range(2,SPAN+2):
            L,rem = divmod(n**len(E)-1,sum(weights))
            if rem or L>SPAN or L<n-1:
                continue
            for mid in combinations(range(1,L),n-2):
                A = (0,)+mid+(L,)
                if gcd(*A)!=1:
                    continue
                candidates += 1
                for signs in product((-1,1),repeat=len(E)):
                    checks += 1
                    Y = image(A,[s*w for s,w in zip(signs,weights)])
                    if Y is not None:
                        assert len(Y)==n**len(E)==max(Y)-min(Y)+1
                        assert line is not None
                        hits += 1
                        successes.add(E)
    return dict(base=b,diameter_survivors=candidates,signed_checks=checks,
                signed_hits=hits,exponent_sets=[list(x) for x in sorted(successes)])


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    results = {}
    hist = Counter()
    div = Counter()
    witnesses = {}
    first_bad = Counter()
    for E in subsets():
        cyc, line = first(E,True),first(E,False)
        a, z = automaton(E)
        assert a == (cyc[0] if cyc else None)
        assert z == (line[0] if line else None)
        assert not line or cyc
        results[E] = (cyc,line)
        name = 'interval' if line else 'cyclic_only' if cyc else 'neither'
        hist[name] += 1
        c,f = exponent_coefficients(E,max(12,1<<E[-1]))
        defect = next((j for j,v in enumerate(c) if v not in (0,1)),None)
        assert (defect is None)==bool(line)
        if defect is not None:
            first_bad[defect]+=1
        if E in ((0,1,5),(0,1,4,5),(0,1,3)):
            witnesses[str(E)]=dict(cyclic=cyc,interval=line,complement=c[:12],
                                    inverse=f[:12],first_nonbinary=defect)
        for b in (2,3,4,6):
            div[b] += power_checks(E,b,c,f)
    tests=[]
    for E,b,tmax in [((0,1,5),2,5),((0,1,5),3,3),((0,1,4,5),2,2),
                     ((0,1,4,5),3,1),((0,2),2,4),((0,2),3,2)]:
        pair=results[E][1] or results[E][0]
        for t in range(1,tmax+1):
            tests.append(digit_trial(E,*pair,b,t))
    rows = [[E,*r] for E,r in results.items()]
    out=dict(width=WIDTH,subsets=len(results),classification=dict(hist),
             least_periods_sha256=sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest(),
             first_nonbinary=dict(first_bad),examples=witnesses,divisor_cutoff=CUTOFF,
             binary_divisor_prefixes=dict(div),other_coefficients=other_bases(),
             union_distance_sets=bounded_unions(),digits=tests,digit_distances=digit_distances(),span=SPAN,exact_ap=[finite_search(results,b) for b in (2,3)])
    print(json.dumps(out,sort_keys=True,indent=2))


if __name__=='__main__':
    main()
