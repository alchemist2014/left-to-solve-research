"""Full-theorem arithmetic, a separate word reconstruction, and finite exact seeds."""
from math import prod
import json


def complete_leaders(q,m):
    modulus = q**m+1
    seen = bytearray(modulus)
    leaders = []
    for a in range(1,modulus):
        if seen[a]:
            continue
        leaders.append(a)
        v = a
        while not seen[v]:
            seen[v] = 1
            v = q*v % modulus
        assert v == a
    return list(reversed(leaders))


def digits(a,q,m):
    word = []
    for _ in range(m):
        a,r = divmod(a,q)
        word.append(r)
    assert a == 0
    return word[::-1]


def decode(word,q):
    a = 0
    for x in word:
        a = q*a+x
    return a


def words(m):
    if m in (2,3,4):
        return 4,[digits(a-1,4,m) for a in complete_leaders(4,m)[:3]]
    if m in (6,8):
        return 2,[digits(a-1,2,m) for a in complete_leaders(2,m)[:3]]
    if m%2:
        l2=(2**(m-1)-1)//3
        return 2,[digits(a-1,2,m) for a in ((2**m+1)//3,l2,l2-2)]
    base,prev=words(m//2)
    assert base==2
    return 2,[[0]+[b for a in w for b in (a,1-a)][:-1] for w in prev]


def formula(q,m):
    h = m & -m
    k = h.bit_length()-1
    d = m//h

    def product(j):
        return prod(q**(2**i)-1 for i in range(j))

    def exact_div(a,b):
        v,r = divmod(a,b)
        assert r == 0
        return v

    top = exact_div(q*(q**m+1)*product(k),2*(q**h+1))
    if d>=3:
        g12=exact_div(product(k)*(q**(m-h)+q**h),q**(h-1)*(q**h+1))
        if d>=5:
            g23=q*product(k+1)
        elif k:
            g23=q**(h//2+1)*product(k)
        else:
            g23=(q-1)**2
        return [top,top-g12,top-g12-g23]
    if m==2:
        return [top,top-(q-1),top-q]
    if m==4:
        return [top,top-q,top-(q-1)*(q*q-1)]
    return [top,top-q*product(k-2),top-q**(h//4+1)*product(k-3)]


def main():
    records=[]
    for q in (2,4,6,8,10,12,16,24,32,64,256):
        for m in range(2,257):
            base,ws=words(m)
            if base>q:
                continue
            triples=[1+decode([x+(q-base)//2 for x in w],q) for w in ws]
            assert triples==formula(q,m)
            if q**m<=1100000:
                full=complete_leaders(q,m)
                assert full[:3]==triples
                records.append(dict(q=q,m=m,nonzero_orbits=len(full),leaders=triples))
    q=4
    m=12
    leaders=formula(q,m)
    proposed=leaders[1]-(q-1)*q*q
    smaller=proposed*q**6 % (q**m+1)
    assert 0<smaller<proposed
    print(json.dumps(dict(word_formula_trials=11*255-3,largest_rank=256,exhaustive=records,
                          q4_m12=dict(actual=leaders,proposed=proposed,smaller=smaller)),indent=2))


if __name__=='__main__':
    main()
