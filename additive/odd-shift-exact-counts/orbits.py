"""Enumerate five-run sets by literal subset sums, then partition by signed unit dilation."""
from fractions import Fraction
from itertools import product
import json


def enumerate_orbits(n,t,h=5):
    modulus = (1<<n)+t
    mask = (1<<modulus)-1
    low_bits = n-h
    tail = [1<<i for i in range(low_bits,n)]
    anchor = tail[0]
    high_sums = sum(1<<(j*anchor) for j in range(1<<h))
    trials = exact = 0
    orbits = {}

    def fold(x):
        r = x%modulus
        return min(r,modulus-r)

    for word in product(range(1,t+1,2),repeat=low_bits):
        trials += 1
        coins = [w<<i for i,w in enumerate(word)]
        occupied = high_sums
        for amount in coins:
            added = ((occupied<<amount)&mask) | (occupied>>(modulus-amount))
            if occupied & added:
                break
            occupied |= added
        else:
            exact += 1
            coins.extend(tail)
            signed = frozenset(fold(a) for a in coins)
            # Each u sends a distinguished signed start in this set to the fixed anchor.
            images = []
            stabilizer = 0
            for start in signed:
                if not all(fold((1<<j)*start) in signed for j in range(h)):
                    continue
                u = anchor*pow(start,-1,modulus)%modulus
                image = tuple(sorted(fold(u*x) for x in signed))
                images.append(image)
                stabilizer += frozenset(image)==signed
            canonical = min(images)
            assert orbits.setdefault(canonical,stabilizer)==stabilizer
    weight = sum(Fraction(1,size) for size in orbits.values())
    return dict(n=n,tested=trials,exact_words=exact,classes=len(orbits),
                stabilizer_sizes=sorted(orbits.values()),normalized_count=str(weight))


if __name__ == '__main__':
    results = {}
    for shift in (9,15):
        results[shift] = [enumerate_orbits(n,shift) for n in range(5,12)]
    print(json.dumps(results,indent=2))
