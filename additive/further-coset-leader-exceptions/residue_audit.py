"""Compare every physical doubling orbit with all gap thresholds."""
from collections import Counter
from math import comb, gcd
import json


def twice_moser(c):
    if c < 0 or c % 2:
        return False
    c //= 2
    while c:
        c, digit = divmod(c, 4)
        if digit >= 2:
            return False
    return True


def layer_count(d, p, h):
    w = (d - p*h)//2
    if w < 1:
        return 0
    total = 0
    for r in range(1, gcd(p, w) + 1):
        if p % r or w % r:
            continue
        phi = sum(gcd(r, i) == 1 for i in range(1, r+1))
        j, v = p//r, w//r
        total += phi * comb(v+j-1, j-1) * 2**(v-1)
    count, remainder = divmod(total, p)
    assert remainder == 0
    return count


def physical(d):
    n = 2**d + 1
    b = (n-3)//6
    seen = bytearray(n)
    gaps_by_layer = Counter()
    leaders = []
    orbit_count = 0
    for a in range(1, n):
        if seen[a]:
            continue
        j = a
        orbit_count += 1
        while not seen[j]:
            seen[j] = 1
            j = 2*j % n
        assert j == a
        digits = format(a-1, '0%db' % d)
        extra = '1' if digits[0] == '0' else '0'
        marks = [i for i, (x, y) in enumerate(zip(digits, digits[1:]+extra)) if x==y]
        if not marks:
            assert a == n//3
            continue
        odd = [g for x,y in zip(marks, marks[1:]+[marks[0]+d]) if (g := y-x)%2]
        p, h = len(odd), min(odd)
        c = b-a
        assert (p==1) == twice_moser(c)
        if p >= 3:
            assert n < 6*(2*c+1)*2**h < 4*n
            gaps_by_layer[p, h] += 1
            leaders.append(c)

    tested = 0
    for p in range(1, d+1, 2):
        for h in range(1, d+1, 2):
            if p == 1:
                continue
            found = sum(count for (size, g), count in gaps_by_layer.items() if size==p and g>=h)
            assert found == layer_count(d,p,h), (d,p,h)
            tested += 1

    for h in range(1,d+1,2):
        physical_count=sum(3*2**h*(2*c+1) < 2*n for c in leaders)
        assert physical_count == sum(layer_count(d,p,h) for p in range(3,d+1,2))

    ordered = sorted(leaders)
    h = ((d-5)//6)*2+1
    u = 2**h
    s = d-3*h-2
    second = {0:6*u*u-2*u-2, 2:8*u*u+6*u-2, 4:24*u*u-2*u-2}[s]//3
    if d >= 7:
        assert ordered[1] == second
    else:
        assert ordered == [4]
    return dict(d=d, positive_orbits=orbit_count, exceptions=len(ordered),
                thresholds=tested, first_four=ordered[:4])


print(json.dumps([physical(d) for d in range(5,22,2)], indent=2))
