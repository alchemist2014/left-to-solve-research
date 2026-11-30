"""Reproduce five exact computations using integer arithmetic. Run inside bwrap."""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb, gcd, isqrt, lcm, prod
from sympy import factorint, primerange, isprime


def primorial():
    primes = list(primerange(2, 4096))
    below, prefix = {}, 1
    for p in primes:
        below[p] = prefix
        prefix *= p
    # For q > 4096 the analytic bound in README applies.
    admissible = [q for q in primes if below[q] <= 8 * q**7]
    solutions, tested = [], 0
    for r in range(1, 9):
        for factors in combinations_with_replacement(admissible, r):
            q = factors[-1]
            if below[q] > r*q**(r-1):
                continue
            exps = Counter(factors)
            if any(e >= p for p, e in exps.items()):
                continue
            tested += 1
            k = prod(factors)
            derivative = sum(k//p for p in factors)
            weight = sum(below[p] for p in factors)
            if derivative % weight == 0:
                ratio = derivative//weight
                assert (ratio == 1) == (len(exps) == r)
                solutions.append((k, ratio))
    print("A400171", "candidate primes",admissible, "multisets tested",tested, "solutions",sorted(solutions))


def binomial():
    # Certification is independent of factorint's internal primality tests:
    # every purported factor carrying multiplicity one or two is itself prime.
    # sympy.isprime is deterministic below 2^64; larger are certified recursively by Pocklington.
    from functools import cache
    @cache
    def prime_cert(p):
        if p < 2**64:
            return bool(isprime(p))
        fs = factorint(p - 1)
        if prod(q**e for q,e in fs.items()) != p-1 or not all(prime_cert(int(q)) for q in fs):
            return False
        return all(any(pow(a, p-1, p) == 1 and gcd(pow(a, (p-1)//q, p)-1, p)==1
                       for a in range(2,1000)) for q in fs)
    candidates = []
    small_max = {2: 0, 3: 0}
    for m in range(2,41):
        delta = comb(4*m,m)-4
        fs = factorint(delta)
        assert prod(p**e for p,e in fs.items()) == delta
        assert all(prime_cert(int(p)) for p in fs)
        for q in {2,3} | {int(p) for p,e in fs.items() if e>=3}:
            n=m*q
            assert (comb(4*n,n)-4) % n**3
            if q>=5:
                x = comb(4*n,n)-4
                v = 0
                while x % q == 0:
                    x //= q
                    v += 1
                assert v < 6
                candidates.append((m,q,v))
        for q in (2,3):
            for a in (1,2,3):
                n = m*q**a
                delta = comb(4*n,n)-4
                assert delta % n**3
            v = 0
            while delta % q == 0:
                delta //= q
                v += 1
            small_max[q] = max(small_max[q], v)
    assert small_max == {2:6,3:4}
    print('A005810: all n=m*q^a, 2<=m<=40, a>=1. Exceptional (m,q,valuation):', candidates, 'small prime maxima',small_max)


def divisor_sequence():
    N=100_000
    a=[0]*(N+1)
    moduli=[1]*(N+1)
    exceptions=[]
    for n in range(1,N+1):
        h=moduli[n]
        a[n]=3 if n==2 else (a[n-1]//h+1)*h
        if n>2 and h>1 and a[n]==a[n-1]+1:
            exceptions.append(n)
        for j in range(2*n,N+1,n):
            moduli[j]=lcm(moduli[j],a[n])
    assert exceptions==[10,25]
    # Disqualify a residue if two forced divisors on the two sides share a prime.
    modulus=27_720
    divisors=[d for d in range(2,modulus+1) if modulus%d==0]
    excluded=sum(gcd(a[gcd(t,modulus)],a[gcd(t-1,modulus)])>1 for t in range(modulus))
    assert all(a[n]%a[d]==0 for n in range(1,101) for d in range(1,n+1) if n%d==0)
    print('A211384',N,exceptions,'modulus, eliminated residues',modulus,excluded,'a(100000) bit length',a[N].bit_length())


def sphere():
    N=80_000
    s=[None]*(N+1)
    for z in range(isqrt(N//3)+1):
        for y in range(z,isqrt((N-z*z)//2)+1):
            for x in range(y,isqrt(N-z*z-y*y)+1):
                k=x*x+y*y+z*z
                if s[k] is None or x-z<s[k]:
                    s[k]=x-z
    high,records=-1,[]
    for k in range(1,N+1):
        if s[k] is not None and s[k]>high:
            records.append(k)
            high=s[k]
        if k%4==0 and s[k] is not None:
            assert s[k]==2*s[k//4]
    assert all(b==4*a for a,b in zip(records[7:],records[12:]))
    print('A395008 bounded check',N,len(records),records)


def echo():
    N=2500
    a=[0,1]
    counts=Counter({1:1})
    gaps=[1]
    seen_pairs=set()
    for n in range(2,N+1):
        gap=1+counts[gaps[-1]]
        assert (gaps[-1],gap) not in seen_pairs
        assert 5*(gap-1)<=4*n-2
        seen_pairs.add((gaps[-1],gap))
        new=a[-1]+gap
        counts.update(new-v for v in a)
        a.append(new)
        gaps.append(gap)
    print('A399492 checked all queries through',N,'a(N)',a[-1],'max gap',max(gaps))
    # For n <= 250, verify the theorem for every represented shift.
    counts=Counter()
    for i,new in enumerate(a[:250]):
        counts.update(new-v for v in a[:i])
        assert 5*max(counts.values(),default=0)<=4*(i+1)-2


if __name__ == '__main__':
    import sys
    jobs={'sphere':sphere,'divisor':divisor_sequence,'binomial':binomial,'primorial':primorial,'echo':echo}
    for key in sys.argv[1:] or jobs:
        jobs[key]()
