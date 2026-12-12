import itertools
import json
import math
import sys
from collections import Counter
from pathlib import Path

def distinct(coins, modulus):
    return len({sum(q) % modulus for j in range(len(coins)+1) for q in itertools.combinations(coins,j)})

def lifts(n,mask):
    half=2**(n-1)+5
    return [(p if p%2 == (mask>>i)&1 else p+half) for i,p in enumerate((1,2,4,8,16))]

lines=Path(sys.argv[1]).read_text().splitlines()
rows=[tuple(map(int,line.split(','))) for line in lines]
assert len(rows)==len(set(rows))
results=[]
for n in range(5,11):
    modulus=2**n+10
    half=modulus//2
    keys={r[1:] for r in rows if r[0]==n}
    freq=Counter()
    masks=Counter()
    failures=[]
    for mask,*ext in sorted(keys):
        coins=lifts(n,mask)+ext
        assert len(coins)==n and distinct(coins,modulus)==1<<n
        odd=sum(x%2 for x in coins)
        freq[odd,coins[4]%2]+=1
        masks[mask]+=1
        if coins[4]%2 and odd>1:
            failures.append(coins)
    if n<=7:
        # Unpruned independent replay using all exterior choices and all subset sums.
        direct=set()
        for mask in range(32):
            block=lifts(n,mask)
            for pair in itertools.combinations(range(1,half),n-5):
                if distinct(block+list(pair),modulus)==1<<n:
                    direct.add((mask,*pair))
        assert direct==keys
    results.append(dict(n=n,N=modulus,candidates=32*math.comb(half-1,n-5),
                        exact=len(keys),multi=sum(v for (odd,t),v in freq.items() if odd>=2),
                        fifth_odd=sum(v for (odd,t),v in freq.items() if t==1),
                        multi_fifth_odd=failures,mask_counts=dict(sorted(masks.items())),
                        joint_odd_fifth=[[a,b,c] for (a,b),c in sorted(freq.items())]))
family=[]
for n in range(5,19):
    N=2**n+10
    M=N//2
    coins=[1,2,M+4,M+8]+[2**i for i in range(3,n-1)]
    assert len(coins)==n and distinct(coins,N)==2**n and M not in coins
    assert coins[3]%2==1 and sum(x%2 for x in coins)==3
    family.append([n,2**n])
print(json.dumps(dict(ranks=results, family_literal_check=family),indent=2))
