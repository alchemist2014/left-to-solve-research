"""Independent right-closed prefix and grid-comparison certificates using integers."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd
import json


def prefix(n, den, L):
    return divmod(L*n-1, den)


def compare_words(base, length, order):
    L = base**(length-1)
    bins = [prefix(x,order,L) for x in range(1,order+1)]
    tested=0
    for x in range(1,order+1):
        for y in range(1,order+1):
            if x==y:
                continue
            physical = tuple((h*x-1)%order > (h*y-1)%order
                             for h in (base**j for j in range(length)))
            i,u=bins[x-1]
            k,w=bins[y-1]
            assert u!=w
            reconstructed = tuple((i%s,u)>(k%s,w)
                                  for s in (base**j for j in reversed(range(length))))
            assert physical==reconstructed
            tested+=1
    return tested


def word_area(base, length):
    L=base**(length-1)
    table=Counter()
    for i,k in product(range(L),repeat=2):
        for tail in (False,True):
            word=tuple((i%s,tail)>(k%s,not tail)
                       for s in (base**j for j in reversed(range(length))))
            table[word]+=1
    for word in product((False,True),repeat=length):
        stays=sum(x==y for x,y in zip(word,word[1:]))
        prob=(Fraction(1,2)*Fraction(base+1,2*base)**stays
              *Fraction(base-1,2*base)**(length-1-stays))
        assert table[word]==2*L*L*prob
    return 2**length


def shifted_area(L, denominator, numerator):
    # Each fine cell is monotone. Its two equal-area comparison triangles
    # have integer sample points at residual thirds in opposite order.
    size=L*denominator
    mod=3*size
    offset=numerator * (mod//denominator)
    matches=0
    for i,j in product(range(size),repeat=2):
        for u,w in ((1,2),(2,1)):
            x=3*i+u
            y=3*j+w
            matches+=x>y and (L*x+offset)%mod>(L*y+offset)%mod
    expected=Fraction(1,4)+(Fraction(numerator,denominator)-Fraction(1,2))**2/L
    assert Fraction(matches,2*size**2)==expected


if __name__=='__main__':
    prefix_pairs = sum(compare_words(b,l,v) for b in (2,3,5)
                       for l in range(1,6) for v in (7,11,13,17,19))
    word_counts = sum(word_area(b,m) for b in (2,3,5) for m in range(1,5))
    correlations=0
    for L in (1,2,3,4,5,8,9,16,25):
        for d in range(1,8):
            for a in range(d):
                if gcd(a,d)==1:
                    shifted_area(L,d,a)
                    correlations+=1
    print(json.dumps(dict(prefix_pairs=prefix_pairs,word_areas=word_counts,
                         shifted_covariance_areas=correlations),indent=2))
