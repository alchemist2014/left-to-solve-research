"""Eliminate possible CRT masks below the explicit analytic bound, modulo primes."""
from functools import cache
from itertools import combinations, product
from math import isqrt, prod
import json


def small_primes(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for x in range(2, isqrt(limit)+1):
        if sieve[x]:
            sieve[x*x::x] = bytes((limit-x*x)//x+1)
    return [i for i in range(2, limit+1) if sieve[i]]


def is_prime(x):
    return x >= 2 and all(x % p for p in range(2, isqrt(x)+1))


@cache
def root_field(a, skip=0):
    """Find a prime field and an element of exact prime order a."""
    ell = a + 1
    while not is_prime(ell) or ell == skip:
        ell += a
    for base in range(2, ell):
        x = pow(base, (ell-1)//a, ell)
        if x != 1:
            assert pow(x, a, ell) == 1
            return ell, x
    raise ValueError(a)


def power_sum(k, s, p, ell):
    """k-th power sum of a pair with sum s and product p."""
    # Keep T_i, T_{i+1}, and p^i as the prefix i of k is read.
    lo, hi, det = 2, s, 1
    for bit in bin(k)[2:]:
        even = (lo*lo-2*det) % ell
        mid = (lo*hi-s*det) % ell
        high = (hi*hi-2*det*p) % ell
        if bit=='0':
            lo,hi,det = even,mid,det*det%ell
        else:
            lo,hi,det = mid,high,det*det*p%ell
    return lo


def coefs(x, xi, even):
    if even:
        return x+xi, 2, x+xi
    return 1+xi, x+xi, 1+x


@cache
def certificate(a, b, even):
    # b is prime; a,b are distinct and both odd.
    ell, root = root_field(a, b)
    for retry in range(2):
        ans=1
        x=1
        for _ in range(a):
            xi = pow(x, -1, ell)
            A,B,C=coefs(x, xi, even)
            val=(pow(A,b,ell)+pow(C,b,ell)-power_sum(b,-B,A*C,ell))%ell
            ans=ans*val%ell
            x=x*root%ell
        predicted=6*pow(2, a+b-2, ell)%ell
        if ans!=predicted:
            return (a,b,ell,root,ans,predicted)
        # A second field can detect equal residues in a first field.
        old=ell
        ell+=a
        while not is_prime(ell) or ell==b:ell+=a
        root=next(r for u in range(2,ell) if (r:=pow(u,(ell-1)//a,ell))!=1)
        assert old!=ell and pow(root,a,ell)==1
    return None


def direct_test():
    tests=0
    for a,b in [(5,7),(5,11),(7,11)]:
        ell=a*b+1
        while not is_prime(ell):ell+=a*b
        def root(p):
            return next(r for u in range(2,ell) if (r:=pow(u,(ell-1)//p,ell))!=1)
        xgen,ygen=root(a),root(b)
        for even in (True,False):
            for k in range(a):
                x=pow(xgen,k,ell);xi=pow(x,-1,ell)
                A,B,C=coefs(x,xi,even)
                expected=prod((A*y+B+C*pow(y,-1,ell))%ell for j in range(b)
                              if (y:=pow(ygen,j,ell)))%ell
                assert expected==(pow(A,b,ell)+pow(C,b,ell)-power_sum(b,-B,A*C,ell))%ell
                tests+=1
    return tests


def main():
    primes=small_primes(400*(63**2+3))
    rows={};explicit=0;large=0;bad=[]
    for n in range(7,64):
        M=2**(n-1)+3
        bound=400*(n*n+3)
        residual=M;factors=[]
        for p in primes:
            if p>bound or residual==1:break
            pk=1
            while residual%p==0:
                pk*=p;residual//=p
            if pk>1:factors.append((p,pk))
        if residual>1 or any(pk>bound for p,pk in factors):
            large+=1
            rows[n]={'reason':'a group exceeds analytic bound'}
            continue
        assert prod(pk for p,pk in factors)==M
        evidence=[]
        for even in (True,False):
            seen=set()
            for labs in product(range(2 if even else 3),repeat=len(factors)):
                groups=tuple(sorted(tuple(p for (p,pk),label in zip(factors,labs) if label==g)
                                    for g in range(2 if even else 3)))
                if groups in seen:continue
                seen.add(groups)
                groups=tuple(g for g in groups if g)
                if len(groups)<2:continue
                pp=dict(factors)
                if max(prod(pp[p] for p in g) for g in groups)>bound:
                    continue
                witness=None
                for left,right in combinations(groups,2):
                    for p,q in product(left,right):
                        found=certificate(min(p,q),max(p,q),even)
                        if found:witness=found;break
                    if witness:break
                if not witness:
                    bad.append((n,even,groups))
                evidence.append({'even_k':even,'group_prime_bases':groups,'witness':witness})
                explicit+=1
        rows[n]={'factors':factors, 'finite_tests':evidence}
    assert not bad,bad
    print(json.dumps(dict(exact_slice_tests=direct_test(), finite_partitions=explicit,
                          ranks_directly_above_bound=large, ranks=rows),indent=2))

if __name__=='__main__':
    main()
