"""Exact ordinary words of length five by direct sums at larger primes."""
from fractions import Fraction
from math import comb
import json


def primitive(p):
    for g in range(2,p):
        if len({pow(g,i,p) for i in range(p-1)})==p-1:
            return g


def table(p):
    g=primitive(p)
    v=p*(p-1)
    # For mark z=g^i, t = i mod (p-1), t = z mod p.
    marks=[(i+(p-1)*((i-pow(g,i,p))%p)-1)%v+1 for i in range(p-1)]
    occupied=bytearray(2*v+2)
    for i,s in enumerate(marks):
        for t in marks[i:]:
            assert not occupied[s+t]
            occupied[s+t]=1
    assert sum(occupied)==v//2
    width=5
    counts=[0]*(1<<width)
    window=0
    for pos in range(1,2*v+1):
        window=((window<<1)|occupied[pos])&31
        if pos>=width:
            counts[window]+=1
    starts=sum(counts)
    assert starts==2*v-width+1
    # Expectation per position = integral of 2u^r(1-u)^(m-r) over [0,1/2].
    expected=[sum(Fraction((-1)**j*comb(width-r,j),(r+j+1)*2**(r+j))
                  for j in range(width-r+1)) for r in range(width+1)]
    max_error=max(abs(Fraction(n,starts)-expected[i.bit_count()]) for i,n in enumerate(counts))
    return {'prime':p,'generator':g,'support':v//2,
            'word_starts':starts,'distinct_words':sum(bool(n) for n in counts),
            'word_counts_in_binary_order':counts,'limiting_law_max_abs_error':str(max_error)}


if __name__=='__main__':
    print(json.dumps([table(p) for p in (53,101,211,503,1009)],indent=2))
