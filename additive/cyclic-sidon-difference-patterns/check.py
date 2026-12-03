"""Independent small-field construction and exact counts for the difference orientation law."""

from collections import Counter
from itertools import product
from math import gcd
import json


def field(p, degree):
    size = p ** degree
    def digits(i):
        return tuple(i // p ** j % p for j in range(degree))
    vectors = [digits(i) for i in range(size)]
    def pack(v):
        return sum(c * p ** j for j, c in enumerate(v))
    def sub(x, y):
        return pack([(a - b) % p for a, b in zip(vectors[x], vectors[y])])
    for reduction in product(range(p), repeat=degree):
        if not reduction[0]:
            continue
        x = 1
        orbit = []
        used = set()
        while x and x not in used:
            used.add(x)
            orbit.append(x)
            c = vectors[x]
            shift = (0,) + c[:-1]
            x = pack([(a + c[-1] * b) % p for a,b in zip(shift, reduction)])
        if len(orbit) == size - 1 and x == 1:
            return orbit, {v:i for i,v in enumerate(orbit)}, sub
    raise AssertionError("No primitive polynomial")


def check(q, p, exponent):
    powers, logs, sub = field(p, 3 * exponent)
    order = len(powers)
    v = q*q + q + 1
    D = {d for d in range(v)
         if sub(sub(0,powers[d]),powers[q*d % order]) == powers[q*q*d % order]}
    assert len(D) == q+1
    den = { (x-y) % v: y for x in D for y in D if x != y}
    assert len(den) == v-1
    for d in range(1,v):
        y = sub(powers[q*d % order], powers[q*q*d % order])
        assert den[d] == logs[y] % v
        for s in range(v):
            delta = (d+s) % v
            if not delta:
                continue
            z = q*(d+s) % order
            diff = sub(1,powers[q*(q-1)*(d+s) % order])
            assert (z + logs[diff]) % v == den[delta]
    units = [u for u in range(1,v) if gcd(u,v)==1]
    bvals = list(range(v))
    if q > 5:
        units = units[:4] + units[-2:]
        bvals = [0, 1, v//3, v//2,v-1]
    variance = 0
    endpoint = 0
    for length in range(1,v+1):
        counts = [sum((d+b)%v < length for d in D) for b in range(v)]
        k = len(D)
        assert sum(counts) == k*length
        assert v*sum(y*y for y in counts) - sum(counts)**2 == q*length*(v-length)
        variance += 1
    affine = balanced = pair_corr = words = 0
    pattern_counts = Counter()
    for a in units:
        for b in bvals:
            affine += 1
            X = sorted((a*d+b-1)%v+1 for d in D)
            diff = Counter(x-y for x in X for y in X)
            B = {t for t in diff if t>0}
            assert len(B)==(v-1)//2
            for s in range(v):
                assert sum(t>=v-s for t in B)==sum(v-x+y<=s for x in X for y in X)
                endpoint += 1
            pos = lambda d: (d-1)%v + 1
            guess = set()
            for d in range(1,v):
                y = pos(a*den[d*pow(a,-1,v)%v]+b)
                flag = 1 - (d+y-pos(d+y))//v
                if flag: guess.add(d)
            assert guess == B
            R = Counter()
            for f, weight in diff.items():
                for g, weight2 in diff.items():
                    R[f-g] += weight*weight2
            assert R[0] == 2*len(X)**2-len(X)
            assert R[v]==R[-v]==0
            for s in range(1,v):
                assert sum(R[t] for t in range(s-2*v,2*v,v))==v+2*q
                corr = sum(r-s in B for r in B)
                crosses = sum(s-r in B for r in B)
                assert R[s] == 2*corr+crosses+2*len(X)*(s in B)
                balanced += 1
                pair_corr += 1
            for length in range(1, min(5,v-1)+1):
                stats=Counter(tuple(int(i+j in B) for j in range(length))
                              for i in range(1,v-length+1))
                assert sum(stats.values())==v-length
                for seq in product(range(2),repeat=length):
                    assert stats[seq]==stats[tuple(1-x for x in reversed(seq))]
                    words+=1
                if a==1 and b==0 and length==3:
                    pattern_counts.update({''.join(map(str,x)):w for x,w in stats.items()})
    return dict(q=q,variance_tests=variance,endpoint_counts=endpoint,affine_lifts=affine,cyclic_affine_offsets=balanced,
                positive_pair_comparisons=pair_corr,word_symmetries=words,
                shift_factorizations=(v-1)*(v-1),length_three_seed=dict(pattern_counts))


if __name__=='__main__':
    print(json.dumps([check(q,p,e) for q,p,e in [(2,2,1),(3,3,1),(4,2,2),(5,5,1),
                                                  (7,7,1),(8,2,3),(9,3,2)]], indent=2))
