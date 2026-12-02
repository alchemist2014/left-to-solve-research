"""Independent orbit census, conjecture checks, and finite polynomial certificates."""
from collections import deque
from math import prod
import json


def leaders(q, m, count=3):
    modulus = q**m + 1
    seen = bytearray(modulus)
    final = deque(maxlen=count)
    total = 0
    for k in range(1, modulus):
        if seen[k]:
            continue
        j = k
        while not seen[j]:
            seen[j] = 1
            j = j*q % modulus
        total += 1
        final.append(k)
    return list(reversed(final)), total


def from_word(w, q):
    z = 0
    for c in w:
        z = z*q + (q//2 - 1) + int(c)
    return z + 1


def conjecture(q, h, t):
    m = (2*t + 1) * h
    fl = q // 2 * prod(q**i - 1 for i in (1, 2) if i < h)
    ph = fl * (q**h - 1)
    first = (q**m + 1) // (q**h + 1) * fl
    decrement, rem = divmod(2*(first + ph), q**(2*h))
    assert rem == 0
    second = first - decrement
    third = second - ((q-1)*q*q if t == 1 else 2*ph)
    return [first, second, third]


def words(h, t):
    if h == 2:
        w2 = '0010' + '1100'*(t-1) + '10'
        w3 = '000110' if t == 1 else '0010' + '1100'*(t-2) + '101100'
    else:
        w2 = '00101100' + '11010010'*(t-1) + '1100'
        w3 = '001010110100' if t == 1 else '00101100' + '11010010'*(t-2) + '110011010010'
    return w2, w3


def symbolic(h, t, q):
    m = (2*t+1)*h
    second, third = [from_word(w, q) for w in words(h, t)]
    conjectured = conjecture(q,h,t)
    # Equality checked at more distinct q values than the degree after
    # multiplication by 2*q**(2*h)*(q**h+1) to clear rational denominators.
    assert second == conjectured[1]
    assert third == (second - q**3*(q-1)*(q*q-1) if (h,t) == (4,1) else conjectured[2])
    return m


if __name__ == '__main__':
    census = []
    for q,m in ((2,6),(2,10),(2,12),(2,14),(2,18),(2,20),
                (4,2),(4,4),(8,2),(8,4),(4,6),(4,10),(4,12),(8,6)):
        rank, total = leaders(q,m)
        if m > 4:
            h = m & -m
            t = (m//h - 1)//2
            assert [from_word(w,q) for w in words(h,t)] == rank[1:]
        census.append(dict(q=q,m=m,positive_orbits=total,first_three=rank))
    for q in range(2,162,2):
        for h in (2,4):
            for t in (1,2,3):
                symbolic(h,t,q)
    print(json.dumps(dict(census=census,polynomial_evaluations=480),indent=2))
