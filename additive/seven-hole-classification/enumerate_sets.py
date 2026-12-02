"""Direct enumeration of every signed system through rank six at shift seven."""
from collections import Counter
from itertools import combinations
from math import gcd
import json


def bit_support(coins, modulus):
    bits = 1
    mask = (1 << modulus)-1
    for coin in coins:
        moved = ((bits << coin) | (bits >> (modulus-coin))) & mask
        if moved & bits:
            return None
        bits |= moved
    return bits


def signed_key(coins, multiplier, modulus):
    vals = [(multiplier*a) % modulus for a in coins]
    return tuple(sorted(min(x, modulus-x) for x in vals))


def known(n):
    # Exhaust every permitted perturbation under Appendix A.1 at shift seven.
    def gen(prefix, running):
        if len(prefix)==n:
            yield tuple((1 << i)+v for i,v in enumerate(prefix))
        else:
            for v in range(running,3):
                yield from gen(prefix+[v], running+v)
    return gen([],0)


def one(n):
    N = 2**n+7
    units = [a for a in range(1,N//2+1) if gcd(a,N)==1]
    exact=set()
    candidates=0
    for coins in combinations(range(1,N//2+1),n):
        candidates+=1
        if bit_support(coins,N) is not None:
            exact.add(coins)
    live=set(exact)
    orbit_sizes=[]
    classes=[]
    while live:
        start=min(live)
        orbit={signed_key(start,u,N) for u in units}
        assert orbit <= live
        live.difference_update(orbit)
        classes.append(start)
        orbit_sizes.append(len(orbit))
    known_reps=set()
    for a in known(n):
        assert bit_support(a,N) is not None
        known_reps.add(min(signed_key(a,u,N) for u in units))
    assert known_reps <= set(classes)
    return dict(n=n, modulus=N, tested=candidates, exact_signed=len(exact),
                actual_subsets=len(exact)*(1<<n), signed_unit_classes=len(classes),
                known_classes=len(known_reps), other_representatives=sorted(set(classes)-known_reps),
                orbit_size_histogram=dict(Counter(orbit_sizes)))


if __name__=='__main__':
    print(json.dumps([one(n) for n in range(2,7)],indent=2))
