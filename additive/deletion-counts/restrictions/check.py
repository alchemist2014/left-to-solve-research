"""Independent finite support search for one double omission."""
from collections import Counter
from itertools import combinations
import json

def region(p,q,r):
    if (p,q,r)==(-1,3,5):return 'special'
    if p>0:return 'positive'
    if p+q<0:return 'negative_outer'
    return 'negative_inner'

def scan():
    totals={key:Counter() for key in ('positive','negative_inner','negative_outer','special')}
    for h in range(9,20,2):
        for p,q,r in combinations(range(-11,12,2),3):
            if q<=0 or -p in (q,r):continue
            counts=totals[region(p,q,r)]
            counts['labels']+=1
            S=[h,h+p,h+q,h+r]
            bound=h+max(0,p)
            must={0,h,h+p,*[s//2 for s in S[1:]]}
            if min(must)<0 or max(must)>bound:continue
            allowed=set(range(bound+1))-must
            for n in range(10,bound+2,8):
                k=(n-2)//4
                for extra in combinations(allowed,n-len(must)):
                    counts['sets']+=1
                    A=must|set(extra)
                    E=[{x for x in A if t-x in A} for t in S]
                    if [len(e) for e in E]!=[3*k+2]+[3*k+1]*3:continue
                    counts['row_sizes']+=1
                    if any(sum(x in e for e in E)!=(2 if x==0 else 3) for x in A):continue
                    counts['occupancy']+=1
                    C=Counter(y-x for x,y in combinations(sorted(A),2))
                    if max(C.values())<=2*k+1:
                        counts['survivors']+=1
                        raise AssertionError((p,q,r,h,A))
    return totals

print(json.dumps(dict(bounded=scan()),indent=2))
