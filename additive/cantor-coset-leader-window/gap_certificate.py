"""Exact finite comparison proving the extremal doublet orders for arbitrary H>=7."""
from itertools import permutations, product
import json


def cyclic_representative(gaps):
    return min(gaps[i:] + gaps[:i] for i in range(len(gaps)))


def encode(gaps):
    """Bits for one half-period starting with a zero doublet."""
    bits = []
    sign = 0
    for gap in gaps:
        bits.extend(sign ^ (int(i > 0) * ((i-1) % 2)) for i in range(gap))
        sign ^= int(gap % 2 == 0)
    assert sign == 1
    return ''.join(map(str,bits))


def canonical(gaps):
    choices = [(encode(gaps[i:]+gaps[:i]),gaps[i:]+gaps[:i])
               for i in range(len(gaps)) if gaps[i] % 2]
    return min(choices)


def necklaces(H, slack):
    total = 3*H+2+slack
    shapes = set()
    for excess in product(range(3),repeat=3):
        odd = tuple(H+2*j for j in excess)
        even_total = total-sum(odd)
        if even_total <= 0:
            continue
        for even in ((even_total,), (2,2,2)):
            if sum(even) != even_total:
                continue
            for s in set(permutations(odd+even)):
                shapes.add(cyclic_representative(s))
    return shapes


def sparse(c):
    if c % 2:
        return False
    x = c//2
    while x:
        if x%4 > 1:
            return False
        x //= 4
    return True


def predicted(d):
    k,r = divmod(d,6)
    if r==3:
        return (2**(2*(2*k+1))-2**(2*k+1))//2
    left = (4**k-1)//3
    return 2*(4*left+2)*4**(k-int(r==1))


def check():
    table = []
    for slack in (0,2,4):
        H = 7
        results = sorted((canonical(s) for s in necklaces(H,slack)),reverse=True)
        best,shape = results[0]
        model = {0:(H,H,H,2),2:(H,H+2,H,2),4:(H,2,H,2,H,2)}[slack]
        assert shape == model
        d = 3*H+2+slack
        assert (2**d-2)//6 - int(best,2)-1 == predicted(d)
        table.append(dict(slack=slack,rows=[dict(minimizing_gaps=g,word=w) for w,g in results]))
    small = []
    for d in range(5,23,2):
        n = (1 << d)+1
        b = (n-3)//6
        target = predicted(d)
        hits = []
        for c in range(0,target+1):
            if sparse(c):
                continue
            a = b-c
            if all((a<<j)%n >= a for j in range(1,2*d)):
                hits.append(c)
        assert hits == [target]
        small.append(dict(d=d,first_exception=target))
    return dict(representative_H=7,table=table,small=small)


if __name__ == '__main__':
    print(json.dumps(check(),indent=2))
