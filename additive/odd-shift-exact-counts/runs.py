"""Check cyclic signed doubling paths in accepted words and balanced divisibility families."""
from itertools import product
from math import gcd
import json


def prime_factors(value):
    factors = []
    divisor = 3
    while divisor * divisor <= value:
        while value % divisor == 0:
            factors.append(divisor)
            value //= divisor
        divisor += 2
    if value > 1:
        factors.append(value)
    return factors


def exact_by_rotation(coins, modulus):
    occupied = 1
    mask = (1 << modulus) - 1
    for amount in coins:
        jump = amount % modulus
        shifted = ((occupied << jump) & mask) | (occupied >> (modulus - jump))
        if shifted & occupied:
            return False
        occupied |= shifted
    return True


def signed_path_lengths(coins, modulus):
    def fold(x):
        residue = x % modulus
        return min(residue, modulus - residue)

    vertices = {fold(x) for x in coins}
    successors = {x: fold(2*x) for x in vertices if fold(2*x) in vertices}
    reached = set()
    lengths = []
    for start in vertices - set(successors.values()):
        length = 0
        x = start
        while x is not None:
            assert x not in reached
            reached.add(x)
            length += 1
            x = successors.get(x)
        lengths.append(length)
    # Exact sets may have short nonunit cycles. Count them as extra runs.
    for start in vertices - reached:
        if start in reached:
            continue
        x = start
        length = 0
        while x not in reached:
            reached.add(x)
            length += 1
            x = successors[x]
        assert x == start
        lengths.append(length)
    return sorted(lengths)


def check_station_bound(t, digits):
    state = [t]
    station = t
    station_count = 1
    transitions = 0
    for digit in digits:
        children = []
        for c in state:
            if c % 2:
                pair = ((c - digit)//2, (c + digit)//2)
            else:
                pair = (c//2, c//2)
            if min(pair) < 0:
                return False
            children.extend(child for child in pair if child)
        assert sum(children) == t
        if sorted(children) != sorted(state):
            transitions += 1
            if len(set(children)) == 1:
                new = children[0]
                assert digit == new and station > new and station % new == 0
                station = new
                station_count += 1
        state = children
    assert station == 1 and state == [1]*t
    groups = station_count - 1
    factors = prime_factors(t)
    levels = len(factors)
    saturated_limit = sum(p-1 for p in factors)
    assert 1 <= groups <= levels and transitions <= t-1
    if groups == levels:
        assert transitions <= saturated_limit
    modulus = (1 << len(digits)) + t
    lengths = signed_path_lengths([w << i for i, w in enumerate(digits)], modulus)
    assert groups*(max(lengths)-1) >= len(digits)-transitions
    if groups == levels or len(digits) >= levels*(t-1):
        assert levels*(max(lengths)-1) >= len(digits)-saturated_limit
    return True


def short_words():
    results = []
    for t in (3,5,7,9,11,13,15,21,25,27):
        h = t.bit_length()
        cases = accepted = 0
        depth = 4 if t < 15 else 3
        for q in range(depth+1):
            for low in product(range(1,t+1,2), repeat=q):
                digits = low+(1,)*h
                n = len(digits)
                exact = exact_by_rotation([w << i for i,w in enumerate(digits)], (1<<n)+t)
                assert exact == check_station_bound(t,digits)
                cases += 1
                accepted += exact
        results.append(dict(shift=t,words=cases,exact=accepted))
    return results


def balanced():
    results = []
    for t in (9,15,21,25,27,45,75,81,105,225):
        divisors = []
        current = t
        for prime in prime_factors(t):
            current //= prime
            divisors.append(current)
        for n in range(len(divisors),81):
            q,r = divmod(n,len(divisors))
            lengths = [q + (j<r) for j in range(len(divisors))]
            digits = [w for w,amount in zip(divisors,lengths) for _ in range(amount)]
            coins = [w << i for i,w in enumerate(digits)]
            assert signed_path_lengths(coins,(1<<n)+t) == sorted(lengths)
            if n <= 13:
                assert exact_by_rotation(coins,(1<<n)+t)
        results.append(dict(shift=t,first_rank=len(divisors),last_rank=80,blocks=len(divisors)))
    return results


def stabilizers():
    results = []
    for p, levels in ((3,2),(3,3),(3,4),(5,2),(5,3),(7,2)):
        t = p**levels
        for q in range(1,13):
            n = q*levels
            modulus = (1<<n)+t
            weights = [p**(levels-1-i//q) << i for i in range(n)]
            def fold(x):
                r = x % modulus
                return min(r,modulus-r)
            signed = {fold(w) for w in weights}
            start = (1<<q)*pow(p,-1,modulus) % modulus
            assert {fold(w*start) for w in weights} == signed
            assert min(j for j in range(1,levels+1) if fold(pow(start,j,modulus))==1)==levels
            # Select the image of a known unit to test every possible stabilizer element.
            start_inv = pow(weights[0],-1,modulus)
            candidates = {fold(w*start_inv) for w in weights if gcd(w,modulus)==1}
            group = {u for u in candidates if {fold(w*u) for w in weights} == signed}
            assert len(group) == levels
        results.append(dict(prime=p,levels=levels,block_sizes=[1,12],stabilizer=levels))
    return results


if __name__ == '__main__':
    print(json.dumps(dict(all_short_words=short_words(),balanced_families=balanced(),
                          prime_power_stabilizers=stabilizers()),indent=2))
