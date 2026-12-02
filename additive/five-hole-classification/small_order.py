"""Check every signed coin set at the exceptional finite sieve modulus 21."""
from itertools import combinations
from math import gcd
import json


def folded(x,n):
    return min(x % n, (-x) % n)


def main():
    n=4
    modulus=21
    all_count=exact_count=outside=0
    sample=None
    templates=[(1,2),(1,3),(3,4)]
    modeled={tuple(sorted((folded(m*a,modulus),folded(m*b,modulus))))
             for a,b in templates for m in range(1,modulus) if gcd(m,modulus)==1}
    for coins in combinations(range(1,modulus//2+1),n):
        all_count+=1
        sums={0}
        for c in coins:
            sums|={(x+c)%modulus for x in sums}
        if len(sums)!=1<<n:
            continue
        exact_count+=1
        center=sum(coins)*pow(2,-1,modulus)%modulus
        profile=tuple(sorted({folded(x-center,modulus) for x in range(modulus) if x not in sums}-{0}))
        if profile not in modeled:
            outside+=1
            sample=sample or (coins,profile)
    print(json.dumps(dict(folded_coin_candidates=all_count,exact_folded_coin_sets=exact_count,
                          nonmodel_sets=outside,example=sample),indent=2))


if __name__=='__main__':
    main()
