"""Exact weight polynomials for signed-unit orbits at two odd shifts."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import groupby, product
import json


@lru_cache(None)
def advance(state, letter):
    children = []
    for carry in state:
        if carry % 2 == 0:
            children.extend([carry//2,carry//2])
        elif carry < letter:
            return None
        else:
            children.extend([(carry-letter)//2,(carry+letter)//2])
    return tuple(sorted(x for x in children if x))


def station_paths(t):
    def visit(state, states, labels):
        yield states, labels
        for w in range(1,t+1,2):
            after = advance(state,w)
            if after is not None and after != state:
                assert len(after) > len(state)
                yield from visit(after,states+[after],labels+[w])
    yield from visit((t,),[(t,)],[])


def deficit(digits,t,h):
    blocks = [(w,len(list(group))) for w,group in groupby(digits)]
    lengths = [b for _,b in blocks]
    if blocks[0][0] == t:
        assert blocks[-1][0] == 1 and len(lengths) >= 2
        lengths[0] += lengths.pop()
    return sum(min(b,h-1) for b in lengths)


def choose_polynomial(base, k):
    # With k long counts, binom(n-base+k-1, k-1) distributes extra loops.
    p = [Fraction(1)]
    for j in range(1,k):
        out = [Fraction(0)]*(len(p)+1)
        for i,a in enumerate(p):
            out[i] += a*Fraction(j-base,j)
            out[i+1] += a/j
        p = out
    return p


def weighted_formula(t):
    h = (2*t).bit_length()
    multiplicity = defaultdict(int)
    paths = 0
    threshold = h
    for states,edges in station_paths(t):
        paths += 1
        loops = [i for i,s in enumerate(states) if len(set(s))==1]
        for counts in product(range(h),repeat=len(loops)):
            counts_at = dict(zip(loops,counts))
            digits = []
            for i,s in enumerate(states):
                digits.extend([s[0]]*counts_at.get(i,0))
                if i < len(edges):
                    digits.append(edges[i])
            digits.extend([1]*h)
            base = len(digits)
            saturated = counts.count(h-1)
            threshold = max(threshold,base+(saturated==0))
            if saturated:
                multiplicity[deficit(digits,t,h),base,saturated] += 1
    by_deficit = defaultdict(list)
    for (b,base,k),freq in multiplicity.items():
        p = choose_polynomial(base,k)
        dest = by_deficit[b]
        dest.extend([Fraction(0)]*max(0,len(p)-len(dest)))
        for i,a in enumerate(p):
            dest[i] += freq*a
    polynomial = []
    for b,p in by_deficit.items():
        quot = [Fraction(0)]*(len(p)-1)
        remainder = p[-1]
        for i in range(len(p)-2,-1,-1):
            quot[i] = remainder
            remainder = p[i]+b*remainder
        assert remainder==0,(t,b,remainder)
        polynomial.extend([Fraction(0)]*max(0,len(quot)-len(polynomial)))
        for i,a in enumerate(quot):
            polynomial[i] += a
    return h,threshold,paths,polynomial,by_deficit


def enumerate_weight(t,n,h):
    # Exhaust every legal low word with an independent state of feasible carries.
    # Edges and h-starts are checked by literal modular arithmetic on the coin set.
    modulus = (1<<n)+t
    initial = frozenset([t])
    @lru_cache(None)
    def choices(state):
        result=[]
        for w in range(1,t+1,2):
            nxt=set()
            for c in state:
                if c%2:
                    nxt.update(((c+w)//2,(c-w)//2))
                else:
                    nxt.add(c//2)
            if min(nxt)>=0:
                result.append((w,frozenset(nxt)))
        return result
    def fold(a):
        r=a%modulus
        return min(r,modulus-r)
    totals = defaultdict(int)
    def visit(i,state,coins):
        if i < n-h:
            for w,nxt in choices(state):
                visit(i+1,nxt,coins+[w<<i])
            return
        marked = {fold(c) for c in coins}|{1<<j for j in range(i,n)}
        starts = sum(all(fold(c<<j) in marked for j in range(1,h)) for c in marked)
        assert starts>0 and len(marked)==n
        totals[n-starts] += 1
    visit(0,initial,[])
    return totals


def main():
    out = []
    for t in (9,15):
        h,n0,paths,p,by_deficit = weighted_formula(t)
        ranks = list(range(h,n0+2))+[n0+5]
        samples = []
        for n in sorted(set(ranks)):
            counts = enumerate_weight(t,n,h)
            value = sum(Fraction(v,n-b) for b,v in counts.items())
            if n>=n0:
                expected = {b:sum(a*n**i for i,a in enumerate(row)) for b,row in by_deficit.items()}
                assert all(counts[b]==v for b,v in expected.items()) and set(counts)<=set(expected)
                assert value==sum(a*n**i for i,a in enumerate(p))
            if n>=(9 if t==9 else 11):
                assert value==sum(a*n**i for i,a in enumerate(p))
            samples.append(dict(n=n,words=sum(counts.values()),orbit_weight=str(value)))
        out.append(dict(t=t,h=h,contracted_paths=paths,valid_from=n0,
                        weighted_polynomial_ascending=[str(a) for a in p],
                        anchors_by_deficit={str(b):[str(a) for a in row] for b,row in sorted(by_deficit.items())},
                        direct_checks=samples))
    print(json.dumps(out,indent=2))


if __name__ == '__main__':
    main()
