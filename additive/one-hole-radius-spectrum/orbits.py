"""Independent unit orbit maxima and Thue-Morse boundary checks."""
from math import gcd, prod
import json


def folded_orbit(a, q, n):
    values = []
    for _ in range(n):
        values.append(min(a,q-a))
        a = 2*a % q
    return values


def expected(n):
    q = 2**n+1
    if n & (n-1) == 0:
        b = 0
        for j in range(n):
            b = 2*b+(j.bit_count()%2)
        d = prod((1 << (1 << j))-1 for j in range(n.bit_length()-1))
        assert q-2*(b+1) == d and gcd(q,d)==1
        return b+1
    if n % 2:
        u = (5*q+3)//12
        assert gcd(u,q)==(3 if n%6==1 else 1)
        return u+(n%6==1)


def exhaustive(n):
    q = 2**n+1
    marked = bytearray(q//2+1)
    best = q
    count = 0
    for a in range(1,q//2+1):
        if marked[a] or gcd(a,q)>1:
            continue
        orbit = folded_orbit(a,q,n)
        assert len(set(orbit)) == n
        for b in orbit:
            marked[b] = 1
        best = min(best,max(orbit))
        count += 1
    target = expected(n)
    if target:
        assert best == target
    return [n,best,count]


def witnesses():
    ranks = sorted(set(range(3,514,2))|{2**i for i in range(12)})
    total = 0
    for n in ranks:
        q = 2**n+1
        a = expected(n)
        values = folded_orbit(a,q,n)
        assert gcd(a,q) == 1 and max(values) == a
        total += n
    return dict(ranks=len(ranks), orbit_entries=total, max_odd=513, max_dyadic=2048)


if __name__ == '__main__':
    print(json.dumps(dict(exhaustive=[exhaustive(n) for n in range(1,21)],
                          witnesses=witnesses()),indent=2))
