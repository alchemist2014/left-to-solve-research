"""Replay the construction, the exact carry certificate, and small exhaustive checks."""
from collections import Counter
from hashlib import sha256
from math import gcd
import json


def top_bits(q):
    return (4*q**3 - 1).bit_length()


def coefficients(q, unit_numerator, bit):
    target = pow((unit_numerator * pow(2, bit, q)) % q, -1, q)
    first = target if target % 2 else target + q
    lower = first + 2*q*((-q*q-first+2*q-1)//(2*q))
    values = list(range(lower, q*q+1, 2*q))
    assert len(values) == q and min(values) >= -q*q
    return values


def centered(x, modulus):
    return min(x % modulus, (-x) % modulus)


def build(n, q, seed):
    modulus = 2**n+1
    unit = pow(q, -1, modulus)
    numerator = (q*unit-1)//modulus
    low_length = n - top_bits(q)
    assert low_length > 0
    chosen = []
    coins = []
    edits = []
    for i in range(n):
        if i < low_length:
            choices = coefficients(q, numerator, i)
            digest = sha256(f'{seed}/{i}'.encode('ascii')).digest()
            multiplier = choices[int.from_bytes(digest, 'big') % q]
            chosen.append(multiplier)
            coins.append(centered(unit*(multiplier << i), modulus))
        else:
            shift = min(range(q), key=lambda e: centered(unit*((1 << i)+e), modulus))
            edits.append(shift)
            coins.append(centered(unit*((1 << i)+shift), modulus))
    assert q*max(coins) <= 2*modulus
    return coins, chosen, edits


def certify(n, q, seed):
    coins, chosen, edits = build(n, q, seed)
    # Unedited total differences are bounded by the sum of absolute weights.
    ordinary_width = sum(abs(s) << i for i,s in enumerate(chosen))
    ordinary_width += (1 << n) - (1 << len(chosen))
    quotient_bound = (ordinary_width + sum(edits))//(2**n+1)
    limit = quotient_bound + sum(edits)
    surviving = Counter({c: 1 for c in range(-limit, limit+1) if c})
    for multiplier in chosen:
        next_counts = Counter()
        for c, count in surviving.items():
            if c % 2 == 0:
                if c//2:
                    next_counts[c//2] += 2*count
            else:
                for signed in (multiplier, -multiplier):
                    after = (c + signed)//2
                    if after:
                        next_counts[after] += count
        surviving = next_counts
    bad = sum(surviving.values())
    total = 1 << len(chosen)
    rate_ppm = (10**6*bad+total-1)//total
    row = dict(n=n, q=q, seed=seed, low_positions=len(chosen), initial_carry_limit=limit,
               bad_fraction_union_bound_millionths=rate_ppm,
               largest_fraction_upper_millionths=(10**6*max(coins)+2**n)//(2**n+1),
               largest_coin_decimal=str(max(coins)), surviving_path_count_decimal=str(bad))
    if rate_ppm < 250000:
        assert 0 not in coins and len(set(coins)) == n
    if n <= 18:
        counts = [1] + [0]*(2**n)
        for coin in coins:
            shifted = counts[-coin:] + counts[:-coin] if coin else counts
            counts = [x+y for x,y in zip(counts, shifted)]
        assert sum(counts)==2**n
        singleton = counts.count(1)
        assert (2**n-singleton)*total <= bad*2**n
        row.update(singleton_subsets=singleton, distinct_residues=sum(v>0 for v in counts))
    return row


def audit_random_transitions(q, k):
    assert 2**k-1 == q and k%2 == 1
    tests = 0
    for a in range(1,q):
        if gcd(a,q)>1:
            continue
        for i in range(k):
            choices = coefficients(q,a,i)
            for c in range(-q*q,q*q+1,2):
                for sign in (-1,1):
                    after = [(c+sign*s)//2 for s in choices]
                    assert max(map(abs,after)) <= q*q
                    expected = (a*(2**i)*c+sign) % q
                    assert all((a*(2**(i+1))*v) % q == expected for v in after)
                    assert after.count(0) == int(expected==0)
                    for j in range(1,(q*q).bit_length()):
                        ndiv = sum(v!=0 and v%(2**j)==0 for v in after)
                        assert ndiv*2**j <= q+2**j
                    tests += len(choices)
    return tests


if __name__ == '__main__':
    cases = [(16,7),(17,7),(18,7),(512,7),(1024,7),(2048,7),(4096,7),(4096,31)]
    print(json.dumps(dict(random_transitions=audit_random_transitions(7,3),
                          certificates=[certify(n,q,'modular-subset-v1') for n,q in cases]),indent=2))
