"""Exact moment feasibility and Boolean-polynomial checks for the coset obstruction."""
from collections import Counter
import json
from random import Random


def histogram_possible(q, m):
    # Independent histogram test at rank five, using all possible integer values
    # of a sum of 31 signs, the two orthogonality moments, and the coset energy.
    assert q == 32
    energy = (2*q-2)*q
    baseline = 2*(q-2)
    outputs = []
    for modulus4 in (1,3):
        options = []
        for b in range(1-q,q,2):
            if b%4 != modulus4:
                continue
            h = (2*m*b)%q
            cost = h*(q-h)-baseline
            if cost <= energy-q*baseline:
                options.append((b, b*b, cost))
        state = {(0,0,0)}
        for _ in range(q):
            state = {(u+b,v+bb,w+c) for u,v,w in state for b,bb,c in options
                     if v+bb <= q*(q-1) and w+c <= energy-q*baseline}
        outputs.append(any(u==0 and v==q*(q-1) for u,v,w in state))
    return any(outputs)


def walsh(vals):
    v = list(vals)
    step = 1
    while step < len(v):
        for origin in range(0, len(v), 2*step):
            for i in range(origin,origin+step):
                a,b=v[i],v[i+step]
                v[i],v[i+step]=a+b,a-b
        step *= 2
    return v


def check_signs(d, mask):
    q=1<<d
    table = walsh([0]+[1-2*((mask>>(j-1))&1) for j in range(1,q)])
    assert sum(table)==0 and sum(x*x for x in table)==q*(q-1)
    assert len({x%4 for x in table})==1
    for s in range(2,d):
        if len({x% (1<<s) for x in table})!=1:
            break
        bit=[((x-table[0])//(1<<s))%2 for x in table]
        if all(bit) or not any(bit):
            continue
        coeff=list(bit)
        for j in range(d):
            for x in range(q):
                if x>>j&1:
                    coeff[x]^=coeff[x^(1<<j)]
        assert all(x.bit_count()<=s-1 for x,coef in enumerate(coeff) if coef)
        assert min(sum(bit),q-sum(bit)) >= q//(1<<(s-1))


if __name__=='__main__':
    excluded=[m for m in range(1,16,2) if not histogram_possible(32,m)]
    assert excluded==[3,5,7,9,11,13]
    cases=Counter()
    rng=Random(84721)
    for d in (2,3,4,5,6,7,8):
        samples=range(1<<((1<<d)-1)) if d<=4 else [
            0, (1<<((1<<d)-1))-1, *[rng.getrandbits((1<<d)-1) for _ in range(256)]]
        for mask in samples:
            check_signs(d,mask)
            cases[d]+=1
    print(json.dumps(dict(rank_five_odd_parts_mod16_excluded=excluded,
                          rank_five_odd_parts_mod16_histogram_feasible=[1,15],
                          sign_tables_by_rank=cases),indent=2))
