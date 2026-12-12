"""Exact renewal calculation, separated examples and finite compact witnesses.

All construction coordinates are doubled here. Normalize after translating
the minimum. Python 3.10 or later. No third-party libraries.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
import json
import random

CASES = (
    (2, (-11, -7, -5, 3, 5, 7, 11, 17), 10, (9, 11, 12, 13, 15, 19)),
    (3, (-23, -17, -15, -3, -1, 3, 7, 15, 17, 23, 29), 14,
     (9, 12, 13, 15, 17, 18)),
)

def renewal(offsets, gaps):
    K = Counter(x-y for x in offsets for y in offsets)
    end = max(K)+max(gaps)
    h = Counter()
    for d in range(1, end+1):
        h[d] = sum((Fraction(K[d-j])+h[d-j]) for j in gaps) / len(gaps)
    assert max(h.values()) == Fraction(11,12)
    assert all(h[d] == 0 for d in K if d > 0)
    # A second calculation enumerates all words until every later term vanishes.
    def terms(s, weight):
        if s > end+max(K):
            return
        if s > 0:
            for d in range(1, end+1):
                check[d] += weight*K[d-s]
        for j in gaps:
            terms(s+j, weight/len(gaps))
    check = Counter()
    terms(0, Fraction(1))
    assert check == h
    assert max(K) < min(gaps)
    assert all(216*v == int(216*v) for v in h.values())
    return dict(gaps=gaps, mean=str(Fraction(sum(gaps),len(gaps))),
                table_times_216=[int(216*h[d]) for d in range(1,end+1)],
                max_at=[d for d in h if h[d]==max(h.values())])

def supports(A, k, v):
    F, T, V = [{x for x in A if j-x in A} for j in (0,6,v)]
    assert len(A)==3*k+2 and len(F)==2*k+2
    assert len(T)==len(V)==2*k+1
    assert not (F & T & V)
    assert len(F&T)==len(F&V)==k+1 and len(T&V)==k
    assert set(A)-F==T&V
    return F,T,V

def direct(A,k,v):
    A = sorted(A)
    F,T,V = supports(set(A),k,v)
    diffs = Counter(y-x for x,y in combinations(A,2))
    assert max(diffs.values())==k+1
    assert [diffs[d] for d in (6,v,v-6)]==[k+1]*3
    def peak(B):
        counts = Counter(x+y for x,y in combinations_with_replacement(B,2))
        return {i:q for i,q in counts.items() if q>k}
    assert peak(A)=={0:k+1,6:k+1,v:k+1}
    assert all(peak(set(A)-{x}) for x in A)
    good = {p for p in combinations(A,2) if not peak(set(A)-set(p))}
    assert good == {p for p in combinations(A,2)
                    if all(set(p)&row for row in (F,T,V))}
    full = sum(set(p)<=F for p in good)
    assert (len(good),full)==((k+1)*(3*k+1),(k+1)**2)
    return dict(k=k,span=(A[-1]-A[0])//2,optimal=len(good),keep_exterior=full)

def compact(seed,k0,v,D,gaps,n,trial):
    # One long renewal path for a finite witness. The existence proof instead
    # uses many independent stationary blocks, with trimming at both ends.
    rng = random.Random(trial)
    x = 101
    A = set(seed)
    for _ in range(n):
        for d in D:
            A.update((x+d,-x+d))
        x += 2*gaps[int(len(gaps)*rng.random())]
    k = k0 + 2*n
    supports(A,k,v)
    a=min(A)
    assert all((z-a)%2==0 for z in A)
    W={(z-a)//2 for z in A}
    L=max(W)
    mask=sum(1<<j for j in W)
    rev=sum(1<<(L-j) for j in W)
    cap=max((mask & (mask>>d)).bit_count() for d in range(1,L+1))
    if cap>k+1:
        return None
    assert cap==k+1
    # Reflect W about each sum. Add one for the possible diagonal.
    bad={}
    for s in range(2*L+1):
        reflected=rev<<(s-L) if s>=L else rev>>(L-s)
        r=((mask & reflected).bit_count()+int(s%2==0 and s//2 in W))//2
        if r>k:
            bad[s]=r
    assert bad=={j//2-a:k+1 for j in (0,6,v)}
    return dict(k=k,trial=trial,n=n,positive_difference_cap=cap,
                N=len(W),span=L,bad_sums=sorted(bad),center=-a)

def run(k0,seed,v,gaps):
    c,w = (v-6)//2,(v+6)//2
    D = (-c,c,w)
    table = renewal([d//2 for d in D],gaps)
    first = Counter([d-x for d in D for x in seed]+[x-d for d in D for x in seed])
    if k0==2:
        assert max(first.values())==5
    A=set(seed)
    separated=[]
    for k in range(k0,20,2):
        separated.append(direct(A,k,v))
        z=10*max(map(abs,A))+101
        A.update(a+d for a in (-z,z) for d in D)
    compact_checks=[]
    for n in (256,512):
        for trial in range(100):
            row=compact(seed,k0,v,D,gaps,n,trial)
            if row:
                compact_checks.append(row)
                break
        else:
            raise AssertionError(('no witness found',k0,n))
    return dict(k0=k0,offsets_doubled=D,renewal=table,
                first_peak=max(first.values()),
                first_positions=sorted(x for x in first if first[x]==max(first.values())),
                separated=separated,compact=compact_checks)

if __name__=='__main__':
    print(json.dumps([run(*row) for row in CASES],indent=2,sort_keys=True))
