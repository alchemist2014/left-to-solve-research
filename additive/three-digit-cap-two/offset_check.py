"""Exact finite tests for the five-bit reduction and the polynomial-offset obstruction."""
from itertools import combinations, combinations_with_replacement
import json
from random import Random

def subsets(xs, size):
    return list(combinations(xs, size))

def pairings(xs):
    return [(p, tuple(v for v in xs if v not in p)) for p in combinations(xs, len(xs)//2)
            if xs[0] in p]

def convolution_parity(left, right):
    result = 0
    while right:
        bit = right & -right
        result ^= left << (bit.bit_length()-1)
        right ^= bit
    return result

def square(poly):
    return convolution_parity(poly, poly)

def bitword(indices):
    return sum(1 << i for i in indices)

def check_shifted():
    rng = Random(2349091)
    # q is an actual low-bit scale, not a field cardinality.
    q = 128
    vertices = tuple(range(7))
    pairs = subsets(vertices, 2)
    triples = subsets(vertices, 3)
    five = subsets(vertices, 5)
    six = subsets(vertices, 6)
    trials = 0
    for _ in range(40):
        # Explicit l and G over F_2[T], including nonconstant coefficients.
        one = [rng.randrange(4) for i in vertices]
        two = {p:rng.randrange(4) for p in pairs}
        def form(pair):
            a,b = pair
            return two.get(tuple(sorted((a,b))), 0)
        def tri(t):
            return (convolution_parity(one[t[0]], form(t[1:]))
                    ^convolution_parity(one[t[1]], form((t[0],t[2])))
                    ^convolution_parity(one[t[2]], form(t[:2])))
        three = {t:tri(t) for t in triples}
        # Lower-degree offsets are arbitrary. Each poly bit encodes a distinct mark.
        middle = {p:rng.randrange(8) for p in pairs}
        flags = {1 << i:rng.randrange(1,32) for i in vertices}
        flags.update({bitword(p):m for p,m in middle.items()})
        flags.update({bitword(t):m for t,m in three.items()})
        marks = {q*w+c for w,m in flags.items() for c in range(m.bit_length()) if m >> c & 1}
        actual = set()
        for a,b in combinations_with_replacement(sorted(marks),2):
            value=a+b
            if value in actual: actual.remove(value)
            else: actual.add(value)
        def eval_gamma(t, fn):
            value=0
            for p,r in pairings(t):
                value ^= convolution_parity(fn(p), fn(r))
            return value
        for s in six:
            assert eval_gamma(s, tri)==0
            assert all(q*bitword(s)+c not in actual for c in range(8))
        for s in five:
            direct=0
            rank_form=0
            for i in s:
                rest=tuple(v for v in s if v!=i)
                if i>0:
                    def contracted(pair):
                        term=tuple(sorted((i-1,)+pair))
                        return three.get(term,0)
                    direct ^= eval_gamma(rest,contracted)
                    rank_form ^= convolution_parity(square(one[i-1]),eval_gamma(rest,form))
                for p,r in pairings(rest):
                    # The ℓG B_0 term, both assignments of two-forms.
                    for p1,p2 in ((p,r),(r,p)):
                        a,b=p2
                        correction=middle[p2]
                        if a>0:
                            correction ^= convolution_parity(one[a-1],form((a-1,b)))
                        if b>0:
                            correction ^= convolution_parity(one[b-1],form((b-1,a)))
                        rank_form ^= convolution_parity(one[i],convolution_parity(form(p1),correction))
            for p in combinations(s,2):
                t=tuple(i for i in s if i not in p)
                direct ^= convolution_parity(three[t],middle[p])
            brute = sum(1<<c for c in range(8) if q*bitword(s)+c in actual)
            assert direct==rank_form==brute,(s,direct,rank_form,brute)
            trials+=1
    return {"actual_mark_sets":40,"five_bit_polynomial_identities":trials,
            "six_bit_polynomial_identities":40*len(six)}

def rank(rows):
    pivots={}
    for r in rows:
        while r:
            k=r.bit_length()-1
            if k not in pivots:
                pivots[k]=r
                break
            r^=pivots[k]
    return len(pivots)

def check_wedge_kernel():
    results=[]
    for n in range(6,13):
        pairs=subsets(range(n),2)
        for b_rank in range(6,n+1,2):
            basis={tuple((2*i,2*i+1)) for i in range(b_rank//2)}
            rows=[]
            aug=[]
            for t in combinations(range(n),4):
                r=0
                gamma=0
                for p,s in pairings(t):
                    if p in basis:r ^= 1 << pairs.index(s)
                    if s in basis:r ^= 1 << pairs.index(p)
                    gamma ^= int(p in basis and s in basis)
                rows.append(r)
                aug.append(r ^ (gamma << len(pairs)))
            dimension=rank(rows)
            assert len(pairs)-dimension==1
            assert rank(aug)==dimension+1
            results.append((n,b_rank))
    return {"symplectic_rank_dimension_cases":len(results), "ambient_dimensions":[6,12],
            "largest_symplectic_rank":12}

def check_product():
    pool=[0,1,2,3]
    matching=[(4,5),(6,7),(8,9),(10,11)]
    edges={tuple(sorted((u,)+p)) for u in pool for p in matching}
    hist={}
    for s in combinations(range(12),6):
        n=sum(int(a in edges and b in edges) for a,b in pairings(s))
        assert n in (0,2)
        hist[n]=hist.get(n,0)+1
    return {"six_subsets":hist,"disjoint_triples":4}

if __name__=="__main__":
    print(json.dumps({"polynomial":check_shifted(), "symplectic":check_wedge_kernel(),
                      "six_bit_control":check_product()},indent=2,sort_keys=True))
