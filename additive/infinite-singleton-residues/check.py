"""Exact bounded parity, carry, support geometry, and control checks."""
from collections import Counter
import json


def pairs(a):
    a=sorted(a)
    return Counter(x+y for j,x in enumerate(a) for y in a[j:])


def product(a,b):
    return Counter(x+y for x in a for y in b)


def square(a):
    return {2*x for x in a}


def odd(a):
    return {x for x,y in a.items() if y%2}


def symprod(a,b):
    return odd(product(a,b))


def check_mod_four(a,b):
    ca,cb=pairs(a),pairs(b)
    xy=product(a,b)
    p=odd(xy)
    # Odd part of the product-of-squares identity.
    left=odd(product(p,p))  # identically even exponents in characteristic two
    assert not any(n%2 for n in left)
    correction={s for s,c in product(p,p).items() if s%2 and (c//2)%2}
    scaled_a={i//2 for i in odd(ca) if i%2}
    scaled_b={i//2 for i in odd(cb) if i%2}
    assert symprod(scaled_a,b) ^ symprod(scaled_b,a) == {i//2 for i in correction}


def matrix_entry(a,q,U,i,t):
    j=(t-i)%q
    if j in U:
        return set()
    return {n//q+(i+j)//q for n in a if n%q==j}


def main():
    small=[{j for j in range(5) if m>>j&1} for m in range(32)]
    for a in small:
        for b in small:
            check_mod_four(a,b)
    tests=0
    for mask in range(256):
        a={j for j in range(8) if mask>>j&1}
        raw=odd(pairs(a))
        for q in (2,3,4,5):
            for U in [{i for i in range(q) if k>>i&1} for k in range(1,1<<q)]:
                finite={j for j in a if j%q not in U}
                avoid={(i+j)%q for i in U for j in U}
                for t in set(range(q))-avoid:
                    projected={n//q for n in raw if n%q==t}
                    finite_pair={n//q for n in odd(pairs(finite)) if n%q==t}
                    for i in U:
                        row={n//q for n in a if n%q==i}
                        projected ^= symprod(row,matrix_entry(finite,q,U,i,t))
                    assert projected==finite_pair
                    tests+=1
    shapes=0
    for q in range(4,41):
        for d in range(1,q):
            cycle=[];x=0
            while x not in cycle:
                cycle.append(x);x=(x+d)%q
            if len(cycle)<4:
                continue
            infinite={0,d}
            ii={(i+j)%q for i in infinite for j in infinite}
            for j in set(range(q))-infinite:
                assert any((i+j)%q not in ii for i in infinite)
                shapes+=1
    J=16
    a={4*(1<<j)+e for j in range(J+1) for e in (0,1)}|{1}
    counts=pairs(a)
    ceiling=4*(1<<J)
    single=[n for n,count in counts.items() if n%2 and count==1 and n<=ceiling]
    assert single==[5] and max(counts.values())==2
    print(json.dumps(dict(witt_finite_pairs=1024, projected_carry_equations=tests,
                          two_infinite_support_tests=shapes,negative_control=dict(
                          least_omitted_even_mark=2*ceiling,checked_through=ceiling,
                          singleton_odd_sums=single,max_multiplicity=max(counts.values()))),indent=2))


if __name__=='__main__':
    main()
