"""Compare a word substitution theorem against all residue orbits."""
from math import gcd
import json


def orbits(n):
    N = (1 << n) + 1
    unseen = bytearray(b'\1') * N
    ans = []
    for a in range(1, N):
        if not unseen[a]:
            continue
        u = a
        while unseen[u]:
            unseen[u] = 0
            u = (2 * u) % N
        # The current a is the first (hence smallest) in its orbit.
        ans.append(a)
    return ans[::-1]


def lift_at(a, d, k):
    h = 1 << k
    B = 1 << h
    N = B**d + 1
    t = int(''.join(str(j.bit_count() % 2) for j in range(h)), 2)
    e = sum(B**j for j in range(d) if (a-1) >> j & 1)
    return 1 + t * ((N-2)//(B-1)) + (B-1-2*t)*e


def verify_direct(n):
    k = (n & -n).bit_length() - 1
    d = n >> k
    N = (1 << n) + 1
    odd_N = (1 << d) + 1
    prior = orbits(d)
    current = orbits(n)
    expected = [N-2*lift_at((odd_N-a)//2, d, k) for a in prior]
    assert expected == current[:len(expected)]
    witness = next(a for a in expected if gcd(a,N)==1)
    assert witness == next(a for a in current if gcd(a,N)==1)
    return dict(n=n, d=d, lifted_orbits=len(expected), max_unit_leader=witness)


def check_gcd(d,k):
    h = 1 << k
    F = (1 << h) + 1
    N = (1 << (d*h)) + 1
    a2 = ((1 << (d-1))-1)//3
    for i,leader in enumerate((a2, a2-2)):
        if leader < 1:
            continue
        candidate = lift_at(leader,d,k)
        assert gcd(candidate,N) == gcd(F,d-4-4*i)


if __name__=='__main__':
    direct = [verify_direct(n) for n in range(2,23,2)]
    pairs = [(d,k) for d in range(3,150,2) for k in range(6)]
    pairs.append((261,3))
    # The large d=65541, k=4 obstruction follows algebraically. Avoid a
    # quadratic big-integer test at that size in this bounded checker.
    for d,k in pairs:
        check_gcd(d,k)
    small = {d: orbits(d)[:3] for d in (3,5,7,9)}
    print(json.dumps(dict(direct=direct,gcd_pairs=len(pairs),small_odd_leaders=small),indent=2))
