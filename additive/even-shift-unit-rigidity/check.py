"""Exact offset recursion and a separate physical-group enumeration."""
from collections import Counter
from itertools import combinations
from math import gcd
import json


def tables(depth, t):
    rows = [((), (0,))]
    for _ in range(depth):
        children = []
        for coins, row in rows:
            k = len(row)
            doubled = tuple((2*b, x) for b, x in coins)
            for b in range(1, k+1, 2):
                for x in range((t//2 if b == k else t)+1):
                    if b == k and x == t//2:
                        continue
                    shifted = [row[(i-b//2) % k]+x-(t if i < b//2 else 0)
                               for i in range(k)]
                    if all(row[i] <= v <= (row[i+1] if i+1<k else t)
                           for i,v in enumerate(shifted)):
                        children.append((doubled+((b,x),), tuple(
                            z for pair in zip(row, shifted) for z in pair)))
        rows = children
    return rows


def physical(n, h, t):
    modulus = 2**n+t
    mask = (1 << modulus)-1
    block = 2**h
    def extend(start, left, support, head):
        if left == 0:
            yield head
            return
        for a in range(start, modulus//2-left+1):
            shifted = ((support << a) & mask) | (support >> (modulus-a))
            if not shifted & support:
                yield from extend(a+1, left-1, shifted|support, head+(a,))
    yield from extend(block, n-h, (1<<block)-1, ())


def first_kind(coins, t):
    n = len(coins)
    modulus = 2**n+t
    for a in coins:
        if gcd(a,modulus)!=1:
            continue
        inverse = pow(a,-1,modulus)
        residues = [u*inverse%modulus for u in coins]
        cumulative = 0
        for j,x in enumerate(sorted(min(v,modulus-v) for v in residues)):
            excess = x-2**j
            if excess<cumulative:
                break
            cumulative += excess
        else:
            if excess<t//2:
                return True
    return False


def main():
    summary = {}
    for t in (2,4,6,8,10,12,16):
        runs = []
        for depth in range(1,7):
            rows = tables(depth,t)
            nonliteral = [c for c,r in rows if c[-1]!=(1,0)]
            multi = [c for c in nonliteral if any(x%2 for _,x in c)]
            if t == 8 and depth>=4:
                assert not nonliteral
            if t == 10 and depth>=5:
                assert not multi
            for coins,row in rows:
                k=2**depth
                gaps = [y-x for x,y in zip(row,row[1:]+(t,))]
                assert gaps[:k//2] != gaps[k//2:]
                if depth>=2 and ((k//2)*coins[-1][1])%t==0:
                    assert coins[-1]==(1,0)
            runs.append(dict(depth=depth, all=len(rows), nonliteral=len(nonliteral),
                             multi_odd_nonliteral=len(multi)))
        summary[t]=runs
    direct = []
    for t,h in ((4,2),(8,3),(8,4),(10,4),(16,4)):
        for depth in (1,2,3,4):
            n=h+depth
            block=2**h
            count=Counter()
            for head in physical(n,h,t):
                count['all']+=1
                if not any(a%2 for a in head):
                    continue
                count['multi_odd']+=1
                coins=tuple(2**i for i in range(h))+head
                if t&(t-1)==0:
                    s=t.bit_length()-1
                    assert set(2**i for i in range(n-s))<=set(coins)
                if t in (8,10):
                    assert first_kind(coins,t)
            direct.append(dict(t=t,low=h,n=n,**count))
    rows=tables(4,10)
    cases = [s for s,r in rows if s[-1]!=(1,0) and any(v%2 for b,v in s)]
    assert len(cases)==3
    print(json.dumps(dict(rows=summary, ten_top_four=cases, physical=direct),indent=2))


if __name__=='__main__':
    main()
