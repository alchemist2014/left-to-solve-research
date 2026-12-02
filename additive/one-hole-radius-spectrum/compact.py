"""Select the exact full-denominator parent for F5, or for a supplied two-prime Fermat number.

The return value c represents parent (2**(d-1)-1)/3-c. No full-rank modulus
or orbit is built; modular powers use exponents directly. The general
two-prime option presupposes that F_k has exactly two distinct primes.
"""
from math import gcd
import argparse
import json


def choose(k, d):
    if d <= 1 or d % 2 == 0:
        raise ValueError('the selector is for odd d at least three')
    b = 1 << (1 << k)
    f = b + 1
    if gcd(f,d-4) == 1:
        return 2,0
    if gcd(f,d-8) == 1:
        return 3,2
    if d%3:
        return 5,10
    if k == 5:
        return 7,34
    b2 = b*b
    b4 = b2*b2
    b6 = b2*b4
    for rank,offset,mask in ((7,34,1+b2+b6),(8,40,1+b4+b6)):
        if gcd(1+pow(b,d,mask),mask) == 1:
            return rank,offset
    return 9,42


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('d',type=int,nargs='+')
    parser.add_argument('--k',type=int,default=5,help='requires omega(F_k)=2')
    args = parser.parse_args()
    if args.k < 0:
        parser.error('k must be nonnegative')
    print(json.dumps([dict(k=args.k,d=d,rank=r,offset=c) for d in args.d
                      for r,c in [choose(args.k,d)]],indent=2))
