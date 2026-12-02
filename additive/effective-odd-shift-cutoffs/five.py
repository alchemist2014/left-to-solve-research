"""Audit integer bounds for the explicit shift-five threshold; no large grids."""
from fractions import Fraction
from itertools import product
from math import gcd
from collections import Counter
import json


def order(v, n):
    return n//gcd(v,n)


def relations():
    circles = 0
    intersections = 0
    for n in range(3,24,2):
        for u,v in product(range(n),repeat=2):
            if gcd(gcd(u,v),n)>1:
                continue
            tests = []
            for a,b in product(range(-4,5),repeat=2):
                if (a,b)==(0,0) or (a*u+b*v)%n:
                    continue
                mult = gcd(a,b)
                j,k = a//mult,b//mult
                d = order(j*u+k*v,n)
                assert mult%d==0
                tests.append((a,b))
                circles += 1
            for i,(a,b) in enumerate(tests):
                for c,d in tests[:i]:
                    det = a*d-b*c
                    if det:
                        assert det % n==0
                        intersections += 1
    return circles,intersections


def power_sums(a,b,e,f,length):
    """Newton sums of z^(2b) + eta^(e-f) z^(b+a) + ... in the eta ring."""
    coefficients={b-a:e-f,b:-f,b+a:-e-f,2*b:-2*f}
    powers=[{}]
    for j in range(1,length+1):
        value=Counter()
        for i,k in coefficients.items():
            if i==j:
                value[k]-=j
            elif i<j:
                for h,u in powers[j-i].items():
                    value[h+k]-=u
        powers.append({h:u for h,u in value.items() if u})
    result=powers[-1]
    width=max(result)-min(result)
    # Moduli d>width have no aliasing. Only distinct odd d=3,...,width need replay.
    energies={}
    for d in [0]+list(range(3,width+1,2)):
        folded=Counter()
        for i,k in result.items():
            folded[i%d if d else i]+=k
        energies[d]=sum(x*x for x in folded.values())
        assert energies[d]>(2*b+1)**2
    return dict(a=a,b=b,power=length,Laurent=result,energies=energies)


def main():
    l1=14
    width=2*25*2**(31*l1)
    assert width<2**440
    assert Fraction(301,2**l1)<Fraction(1,32)
    # Jensen on |theta| <= 1/12 gives log(2)/6 > 1/10.
    # log(2)=2*(1/3+1/(3*3^3)+...) > 2/3.
    assert Fraction(2,3)/6>Fraction(1,10)
    assert width+(4*width**2+1)*(3+6*width) < 40*width**3 < 2**1326
    l2=2**1328
    n0=2**1340
    assert l2-9>2**1326+1
    assert n0//4>2**1326+1
    assert 441+6+31*l2<2**1334<n0
    assert 32*128*129<2**(128//4)
    assert 301*2**640 < 2**659
    assert 21000//4>641
    assert 1+440+6+31*660<21000
    # In Dobrowolski's original exponential use .785<1, 3^(3/4)<3,
    # log(5)<1.61 and log(2)>2/3, so 2exp(3*25*1.61)<2^200.
    assert 1+3*25*Fraction(161,100)*Fraction(3,2)<200
    r,s=relations()
    print(json.dumps(dict(first_character_cutoff_bits=width.bit_length(),
                         log2_reciprocal_mahler_gap_upper_bound="2^1326",
                         elementary_second_clipping_parameter="2^1328",
                         elementary_sufficient_rank="2^1340",
                         sparse_second_clipping_parameter=660,sufficient_rank=21000,
                         power_sums=[power_sums(1,2,0,1,5),power_sums(1,3,0,1,7),
                                     power_sums(3,4,-1,-1,7)],
                         primitive_line_checks=r,independent_determinants=s),indent=2))


if __name__=='__main__':
    main()
