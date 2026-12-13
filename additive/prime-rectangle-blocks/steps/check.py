"""Exact checks for the change of progression step. Python 3.9+."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from json import dumps
from math import comb, factorial, gcd, prod


COEFFICIENTS = ((1,1), (-2,-2), (1,-1), (2,3), (1,1,1), (-2,3,-2),
                (-2,3,3), (2,-2,2,-2), (1,1,1,-3), (1,2,3,6))
STEPS = ((1,1), (2,3), (3,2), (4,6), (6,4), (7,1), (11,7), (997,2), (997,997))


def preimages():
    # After translating the input residue, a single congruence remains.
    counts = Counter()
    for d,e,c in product(range(1,13),range(1,13),(-3,-2,-1,1,2,3)):
        g = gcd(abs(c)*d,e)
        dx = d*e//g
        for offset in range(abs(c)*d):
            for length in range(1,15):
                y = [offset+j*e for j in range(length)]
                hits = sorted(t//c for t in y if t % (abs(c)*d) == 0)
                limit = 1+(length-1)*gcd(d,e)//d
                exact_max = 1+(length-1)*g//(abs(c)*d)
                assert len(hits) <= exact_max <= limit
                assert all(b-a == dx for a,b in zip(hits,hits[1:]))
                counts.update(tested=1, empty=int(not hits), multiple=int(len(hits)>1),
                              sharp_nontrivial=int(len(hits)==limit and limit>1))
    # Omitting gcd(d,e) fails on 0,4,8,12 in residue 0 mod 6.
    control = [x for x in range(0,13,4) if x%6 == 0]
    assert len(control) == 2 > 1+3//6
    return counts


def orbit_data(A, c):
    # Group equal signed coefficients. Retain the first coordinate for
    # exact comparison to the anchored conditional distribution.
    groups = list(Counter(c).items())
    n = len(A)
    C = prod(factorial(r) for _,r in groups)
    V = [prod(comb(k+r-1,r) for _,r in groups) for k in range(n+1)]
    choices = []
    for t,r in groups:
        row = []
        for xs in combinations_with_replacement(A,r):
            freq = Counter(xs)
            weight = factorial(r)//prod(factorial(k) for k in freq.values())
            row.append((t*sum(xs),weight,freq))
        choices.append(row)
    orbit, ordered, tagged = Counter(), Counter(), Counter()
    for parts in product(*choices):
        y = sum(part[0] for part in parts)
        weight = prod(part[1] for part in parts)
        orbit[y] += 1
        ordered[y] += weight
        for x,k in parts[0][2].items():
            q,rem = divmod(weight*k,groups[0][1])
            assert rem == 0
            tagged[x,y] += q
    assert sum(orbit.values()) == V[n] and sum(ordered.values()) == n**len(c)
    # Independent ordered enumeration, without grouping equal coefficients.
    direct = Counter()
    tails = Counter()
    for xs in product(A, repeat=len(c)):
        y = sum(a*b for a,b in zip(c,xs))
        direct[xs[0],y] += 1
        tails[y-c[0]*xs[0]] += 1
    assert direct == tagged
    assert all(t%n == 0 for t in tails.values())
    loss = V[n]-len(orbit)
    padding = C*V[n]-n**len(c)
    overlap = sum(min(C*(orbit[y]-1), C*orbit[y]-ordered[y]) for y in orbit)
    assert sum(abs(ordered[y]-C) for y in orbit) == C*loss+padding-2*overlap
    return V,loss,tagged,tuple(tails),tuple(orbit)


def subsets(A,c,V,loss):
    count = 0
    for k in range(1,len(A)+1):
        for B in combinations(A,k):
            step = gcd(*(x-B[0] for x in B)) or 1
            M = 1+(B[-1]-B[0])//step
            sums = {0}
            for a in c:
                sums = {y+a*x for x in B for y in sums}
            assert 0 <= V[k]-len(sums) <= loss
            assert V[k] <= 1+(M-1)*sum(map(abs,c))+loss
            count += 1
    return count


def conditions(A,c,V,loss,tagged,tails,S):
    count = Counter()
    n = len(A)
    peak = Counter()
    for (x,y),w in tagged.items():
        peak[y] += w
    height = max(peak.values())
    center = min(y for y in S if peak[y] == height)
    for d,e in STEPS:
        width = sum(map(abs,c))
        windows = ((min(S),n**len(c)), (max(S)-e*(n-1),2*n-1), (center,1))
        for anchor,(start,length) in product(sorted({x%d for x in A}),windows):
            B = tuple(x for x in A if x%d == anchor)
            def inside(y):
                return start <= y < start+length*e and (y-start)%e == 0
            M = 1+(length-1)*gcd(d,e)//d
            limit = max(k for k in range(n+1) if V[k] <= 1+(M-1)*width+loss)
            all_hits = sum(w for (x,y),w in tagged.items() if x%d == anchor and inside(y))
            assert all_hits <= n**(len(c)-1)*min(len(B),limit)
            for b in tails:
                hit = [x for x in B if inside(c[0]*x+b)]
                assert len(hit) <= limit
                if hit:
                    dx = d*e//gcd(d*abs(c[0]),e)
                    assert all((x-hit[0])%dx == 0 for x in hit)
                    assert hit[-1]-hit[0] <= (M-1)*dx
            count.update(progressions=1, offsets=len(tails),
                         suppressed=int(limit<len(B)), met=int(limit<len(B)
                         and all_hits == n**(len(c)-1)*limit))
            if length > 1 and d//gcd(d,e) >= length and loss == 0:
                assert limit == 1
                count["separated_exact"] += 1
    return count


def run():
    # Every subset of 0..6 of size 2..5 containing zero, plus three controls.
    families = [(0,)+A for k in range(1,5) for A in combinations(range(1,7),k)]
    families += [tuple(997*(16**i-1) for i in range(5)), tuple(6*i for i in range(5)),
                 (0,997)]
    totals = Counter()
    for A,c in product(families,COEFFICIENTS):
        V,loss,tagged,tails,S = orbit_data(A,c)
        if A == (0,1,2,3,4) and c == (1,1):
            assert V[5] == 15 and len(S) == 9 and loss == 6
        if A == (0,997) and c == (1,1):
            assert loss == 0 and tagged[0,997]+tagged[997,997] == 2
        totals.update(cases=1, ordered_tuples=len(A)**len(c), orbits=V[-1],
                      exact=int(loss==0), subsets=subsets(A,c,V,loss))
        totals.update(conditions(A,c,V,loss,tagged,tails,S))
    assert totals["met"] and totals["separated_exact"]
    return totals


if __name__ == "__main__":
    print(dumps(dict(preimage=preimages(), coefficients=COEFFICIENTS,
                     steps=STEPS, families=run()), indent=2))
