"""Enumerate collisions directly, then recover exactly the nontrivial ordered pairs by terminal carries."""
from collections import defaultdict
from itertools import product
import json


def mask_sum(word, coins):
    return sum(value for i,value in enumerate(coins) if word >> i & 1)


def check_case(low, edits):
    L, H = len(low), len(edits)
    P = 1 << (L+H)
    N = P+1
    low_mod, high_mod = 1 << L, 1 << H
    weights = [(1 << i)*u for i,u in enumerate(low)] + [low_mod*(1<<i) for i in range(H)]
    unedited = [mask_sum(w,weights) for w in range(P)]
    edit = [mask_sum(w,edits) for w in range(high_mod)]
    groups = defaultdict(list)
    for x in range(P):
        groups[(unedited[x]+edit[x>>L])%N].append(x)
    direct = {(x,y) for words in groups.values() for x in words for y in words if x!=y}
    # Bound possible initial c by direct magnitude irrespective of coin signs.
    zcap = (sum(abs(w) for w in weights)+sum(abs(e) for e in edits))//N
    ccap = zcap+sum(abs(e) for e in edits)
    kcap = max(ccap,max(abs(u) for u in low))
    recovered = set()
    for x in range(P):
        hx=x>>L
        for k in range(-kcap,kcap+1):
            if k==0:
                continue
            hy=(hx+k)%high_mod
            z=(hy-hx-k)//high_mod
            c=z+edit[hx]-edit[hy]
            if abs(z)>zcap or abs(c)>ccap:
                continue
            carry=c
            y=hy<<L
            for i,u in enumerate(low):
                xi=(x>>i)&1
                yi=(xi+carry)%2
                y |= yi<<i
                new=carry+(xi-yi)*u
                assert new%2==0
                carry=new//2
            if carry!=k:
                continue
            assert y!=x and unedited[y]-unedited[x]==z*N+edit[hx]-edit[hy]
            recovered.add((x,y))
    assert direct==recovered
    return len(direct),int(any((x>>L)==(y>>L) for x,y in direct))


def main():
    cases=pairs=large_wrap=0
    for L,H in [(1,1),(2,1),(2,2),(3,2),(2,3)]:
        for low in product((-3,1,5),repeat=L):
            for edits in product((0,2),repeat=H):
                p,k=check_case(low,edits)
                pairs+=p
                large_wrap+=k
                cases+=1
    print(json.dumps(dict(configurations=cases,ordered_collisions=pairs,
                     configurations_with_equal_high_word_collision=large_wrap,
                     low_odd_lifts=[-3,1,5],high_edits=[0,2],
                     low_high_lengths=[[1,1],[2,1],[2,2],[3,2],[2,3]]),indent=2))


if __name__=='__main__':
    main()
