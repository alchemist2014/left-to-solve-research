"""Exact arithmetic checks of unit choice, edited integer sums and modular projection."""
from collections import Counter, defaultdict
from itertools import product, combinations
from math import gcd
import json


def prime_divisors(n):
    primes = []
    for p in range(2, n+1):
        if p*p > n:
            break
        if n % p == 0:
            primes.append(p)
            while n % p == 0:
                n //= p
    if n > 1:
        primes.append(n)
    return primes


def select_unit(n, q):
    j = 2 * 4**len(prime_divisors(n))
    lo = n // q
    lam = next(x for x in range(lo, lo+j+1) if gcd(x,n) == 1)
    assert abs(q*lam-n) <= q*j
    return lam


def norm(v, n):
    x = v % n
    return min(x, n-x)


def binary_sums(weights):
    sums = [0]
    for w in weights:
        sums.extend([v+w for v in sums])
    return sums


def projections():
    cases = tight_occ = tight_single = 0
    for length in range(1, 8):
        for a in product(range(4), repeat=length):
            if not sum(a):
                continue
            ds = sum(v > 0 for v in a)
            us = a.count(1)
            for modulus in range(1, length+3):
                fibers = [0] * modulus
                for t,v in enumerate(a):
                    fibers[(t-4) % modulus] += v
                dm = sum(v > 0 for v in fibers)
                um = fibers.count(1)
                assert 0 <= ds-dm <= max(0,length-modulus)
                assert 0 <= us-um <= 2*(ds-dm)
                tight_occ += ds > dm and ds-dm == length-modulus
                tight_single += ds > dm and us-um == 2*(ds-dm)
                cases += 1
    return dict(multiset_modulus_cases=cases, positive_tight_support=tight_occ,
                positive_tight_singleton=tight_single)


def systems():
    counts = Counter()
    for bits, q, seed, wide in product((8,9,10), (3,5), range(4), (2,4)):
        p = 2**bits
        high = bits-3
        raw_scale = 2**(bits-high)
        dmax = (q*wide)*(raw_scale-1) + high*(q-1)
        for n in sorted({p-18,p-5,p-1,p,p+1,p+17,2*p,3*(p//2)}):
            lam = select_unit(n,q)
            counts['noncoprime_phase_and_modulus'] += gcd(q,n)>1
            lifts = []
            for i in range(bits-high):
                allowed = [v for v in range(-q*wide, q*wide+1) if v % 2 and (2**i*v-1)%q == 0]
                assert len(allowed)==wide
                lifts.append(allowed[(seed*(2*i+1)+i) % wide])
            weights = [2**i*v for i,v in enumerate(lifts)]+[2**i for i in range(bits-high,bits)]
            edits = [min(range(q),key=lambda e:norm(lam*(w+e),n)) for w in weights[bits-high:]]
            total_edit = binary_sums(edits)
            raw_low = binary_sums(weights[:bits-high])
            raw = binary_sums(weights[:bits-high]+[w+e for w,e in zip(weights[bits-high:],edits)])
            d = max(0,p-n)
            raw_groups = defaultdict(list)
            mod_groups = defaultdict(list)
            for x,v in enumerate(raw):
                raw_groups[v].append(x)
                mod_groups[v%n].append(x)
                assert -dmax <= v <= p+dmax
            counts['systems'] += 1
            counts['words'] += p
            assert len(raw_groups)-len(mod_groups) <= max(0,p+2*dmax+1-n)
            u = sum(len(g)==1 for g in raw_groups.values())
            um = sum(len(g)==1 for g in mod_groups.values())
            assert u-um <= 2*(len(raw_groups)-len(mod_groups))
            for x,v in enumerate(raw):
                h = x//raw_scale
                if 2*dmax+d < raw_scale*h < p-2*dmax-d:
                    assert all(raw[y]==v for y in mod_groups[v%n])
                    counts['retained_central_words'] += 1
            for g in raw_groups.values():
                for x,y in combinations(g,2):
                    hx,hy=x//raw_scale,y//raw_scale
                    c=total_edit[hx]-total_edit[hy]
                    assert c+raw_low[x%raw_scale]-raw_low[y%raw_scale]==raw_scale*(hy-hx)
                    # Reconstruct the endpoint independently by decoding each low bit.
                    k=c
                    for i,lift in enumerate(lifts):
                        bit=(x>>i) & 1
                        expected=((y>>i)&1)
                        assert expected==(bit^(k&1))
                        k=(k+(bit-expected)*lift)//2
                    assert k and hy==hx+k and c==total_edit[hx]-total_edit[hx+k]
                    counts['raw_collision_pairs']+=1
            folded=binary_sums([norm(lam*(w+e),n) for w,e in zip(weights,[0]*(bits-high)+edits)])
            assert sorted(Counter(v%n for v in folded).values()) == sorted(map(len,mod_groups.values()))
    return dict(sorted(counts.items()))


def unit_tests():
    count = coprime_ignored = max_distance_numerator = 0
    for n in range(2,1025):
        j=2 * 4**len(prime_divisors(n))
        for q in range(3,46,2):
            lam=select_unit(n,q)
            error=abs(q*lam-n)
            max_distance_numerator=max(max_distance_numerator,error)
            coprime_ignored += gcd(n,q)>1
            for w in (1,2,13,47,2**12):
                lowest=min(norm(lam*(w+e),n) for e in range(q))
                assert 2*q*lowest <= n+2*q*q*j
            count += 1
    return dict(unit_choices=count, noncoprime_q_and_n=coprime_ignored,
                high_grid_bounds=5*count,max_q_times_unit_error=max_distance_numerator)


def edited_distinctness():
    counts=Counter()
    for bits,q,wide in product(range(8,15),(3,5,7),(2,4)):
        p=2**bits
        for n in sorted({p//2,p//2-1,3*p//4,p,p-1,p+1,2*p}):
            lowbits=4
            candidates=[{2**i*v for v in range(-q*wide,q*wide+1)
                         if v%2 and (2**i*v-1)%q==0} for i in range(lowbits)]
            vals=set.union(*candidates)
            if 2*max(abs(v) for v in vals)>=n:
                continue
            limit=2*bits*wide+2*bits+2
            if n//gcd(q,n)<=limit:
                continue
            lam=select_unit(n,q)
            avoid={0}|{s*v%n for v in vals for s in (-1,1)}
            for i in range(lowbits,bits):
                w=2**i
                e0=min(range(q),key=lambda e:norm(lam*(w+e),n))
                j=next(j for j in range(limit+1) if (w+e0+j*q)%n not in avoid)
                v=w+e0+j*q
                assert norm(lam*v,n)<=norm(lam*(w+e0),n)+j*abs(lam*q-n)
                avoid.update((v%n,-v%n))
                counts['high_edits']+=1
                counts['needed_extra_step']+=bool(j)
                counts['avoided_zero_nearest_edit']+=(w+e0)%n==0
                counts['maximum_j']=max(counts['maximum_j'],j)
            counts['systems']+=1
    return dict(counts)


if __name__ == '__main__':
    print(json.dumps(dict(projection=projections(), small_systems=systems(),
                          unit_and_grid=unit_tests(), distinct_high_edits=edited_distinctness()),indent=2))
