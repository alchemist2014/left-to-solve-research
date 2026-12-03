"""Build Teichmuller representatives using binary Witt coordinates; project and test."""
from collections import Counter
from itertools import product
from functools import lru_cache
import json


# Irreducible binary polynomials for the odd ranks used here.
MODULI = {1: 0b11, 3: 0b1011, 5: 0b100101, 7: 0b10000011}


def mult(x, y, modulus):
    limit = 1 << (modulus.bit_length()-1)
    result = 0
    while y:
        if y & 1:
            result ^= x
        x <<= 1
        if x & limit:
            x ^= modulus
        y >>= 1
    return result


@lru_cache(maxsize=None)
def representatives(b):
    mod = MODULI[b]
    q = 1 << b
    root = {mult(x, x, mod): x for x in range(q)}
    assert len(root) == q
    marks = []
    for x in range(q):
        carry = 0
        for i in range(b):
            if x >> i & 1:
                carry ^= mult(1 << i, x % (1 << i), mod)
        y = root[carry]
        marks.append(tuple((x >> i & 1)+2*(y >> i & 1) for i in range(b)))
    differences = Counter(tuple((a-c)%4 for a,c in zip(u,v))
                          for u in marks for v in marks if u != v)
    assert len(differences) == q*q-q and set(differences.values()) == {1}
    assert all(any(xi % 2 for xi in x) for x in differences)
    return marks


def verify(b, a, d, m):
    assert b % 2 and 1 <= a <= d <= b and m % 2
    q = 1 << b
    radices = (4,)*a + (2,)*(d-a)
    points = list(product(*(range(j) for j in radices)))
    n = len(points)
    kernel = q*q//n
    sigma = next((s for s in (1,-1) if (2*kernel*m*(m-s)) % q == 0), None)
    if sigma is None:
        return None
    constant = 4*m**4*kernel - 2*kernel*m*(m-sigma)//q
    ds = Counter(tuple(y % v for y,v in zip(x,radices)) for x in representatives(b))
    f = {}
    for x in points:
        minus = tuple((-y)%v for y,v in zip(x,radices))
        nterm = q//(1 << a) if all(y % 2 == 0 for y in x) else 0
        f[x] = constant + 2*m*m*nterm - sigma*m*(ds[x]+ds[minus])
    r = (1 << ((b+1)//2))*m
    assert min(f.values()) >= 0 and sum(f.values()) == r**4
    # Exact separable Gaussian integer DFT, radix-2 and radix-4 butterflies.
    freq = {x:(v,0) for x,v in f.items()}
    for i, radix in enumerate(radices):
        out = {}
        for x in points:
            re = im = 0
            for y in range(radix):
                v, w = freq[x[:i]+(y,)+x[i+1:]]
                j = (4//radix*x[i]*y)%4
                plus, imag = [(v,w),(-w,v),(-v,-w),(w,-v)][j]
                re += plus
                im += imag
            out[x] = (re,im)
        freq = out
    for x,(re,im) in freq.items():
        assert im == 0
        if not any(x):
            assert re == r**4
        elif any(t % 2 for t in x[:a]):
            assert abs(re) == r
        else:
            assert re == r*r
    if n <= 64:
        counts = Counter()
        for i,x in enumerate(points):
            for y in points[i:]:
                z = tuple((p+s)%v for p,s,v in zip(x,y,radices))
                counts[z] += f[x]*f[y] if x != y else f[x]*(f[x]-1)//2
        assert len(counts) == n and set(counts.values()) == {r**4*(r**4-1)//(2*n)}
    return dict(parent_rank=b, quartic_rank=a, total_rank=d, odd_part=m, parameter=r,
                checked_characters=n, checked_pair_counts=n if n <= 64 else 0,
                requires_fractional_parent=(2*m*(m-sigma))%q != 0,
                min_entry=min(f.values()), max_entry=max(f.values()))


if __name__ == '__main__':
    records = [v for b in MODULI for d in range(1, b+1) for a in range(1, d+1)
               for m in (1,3,5,7,9) if d+a <= 10 and (v := verify(b,a,d,m))]
    print(json.dumps(dict(
        cases=len(records), characters=sum(t['checked_characters'] for t in records),
        pair_counts=sum(t['checked_pair_counts'] for t in records),
        fractional_parents=sum(t['requires_fractional_parent'] for t in records),
        rds_differences=sum((1 << b)*((1 << b)-1) for b in MODULI), tests=records
    ), indent=2))
