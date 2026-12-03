"""Independent exhaustive submask computation for every affine lift through field order 5."""
from collections import Counter
from itertools import combinations_with_replacement
from math import gcd
from pathlib import Path
import json
import sys
weight=int(sys.argv[1]) if len(sys.argv)>1 else 1

folder=Path(__file__).parent
counts={}
for row in (folder/('maxima.txt' if weight==1 else f'maxima-{weight}.txt')).read_text().splitlines():
    family,q,*raw=row.split()
    vals=[int(x) for x in raw]
    v,k,lifts,*_=vals
    counts[family,int(q)]=(v,k,lifts,vals[8:8+k+1],vals[8+k+1:])
assert all(len(r[3])==len(r[4])==r[1]+1 and sum(r[3])==sum(r[4])==r[2] for r in counts.values())
lifts_checked=subsets=0
for row in (folder/'parents.txt').read_text().splitlines():
    family,q,v,k,*words=row.split()
    q,v,k=map(int,(q,v,k))
    if q>5: continue
    marks=list(map(int,words)); histogram=[Counter(),Counter()]
    for a in range(1,v):
        if gcd(a,v)!=1:continue
        for b in range(v):
            lift=sorted((a*i+b-1)%v+1 for i in marks)
            best=[0,0]
            for mask in range(1<<k):
                sub=[x for j,x in enumerate(lift) if mask>>j&1]
                seen=set(sub); bad=[False,False]
                for x,y,z in ((x,y,z) for x in sub for y,z in combinations_with_replacement(sub,2)):
                    if weight*x+y+z in seen:
                        bad[0]=True
                        if x!=y and x!=z and y!=z:bad[1]=True
                for r in (0,1):
                    if not bad[r]:best[r]=max(best[r],len(sub))
                subsets+=1
            for j,n in enumerate(best):histogram[j][n]+=1
            lifts_checked+=1
    for h,expected in zip(histogram,counts[family,q][3:]):
        assert [h[i] for i in range(k+1)]==expected
print(json.dumps({'families':3,'parent_orders':len(counts),'parameter_pairs':sum(x[2] for x in counts.values()),'independently_checked_lifts':lifts_checked,'exhaustive_subsets':subsets},indent=2))
