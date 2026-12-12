from collections import Counter
from itertools import combinations
out={e:Counter() for e in (-1,0,1)}
for H in range(1,20,2):
    for p,q,r in combinations(range(-11,12,2),3):
        if q<0 or p+r!=2*q or p==-q:continue
        sums=[H,H+p,H+q,H+r]
        bound=H+max(p,0)
        needed={0,H,H+p,*[s//2 for s in sums[1:]]}
        if min(needed)<0 or max(needed)>bound:continue
        free=sorted(set(range(bound+1))-needed)
        for k in range(2,7):
            for e in (-1,0,1):
                b=2*k+e
                n=b+2*k+1
                if (b+k)%2==0 or n>bound+1:continue
                C=out[e]; C['cases']+=1
                for tail in combinations(free,n-len(needed)):
                    C['sets']+=1
                    A=needed|set(tail)
                    E=[{x for x in A if s-x in A} for s in sums]
                    if [len(t) for t in E]!=[b+k+1]+[b+k]*3:continue
                    C['row_sizes']+=1
                    if set.union(*(A-t for t in E[1:]))!=E[0]:continue
                    C['cover']+=1
                    gaps=Counter(y-x for x,y in combinations(sorted(A),2))
                    if max(gaps.values())<=b:raise AssertionError((H,p,q,r,k,b,A))
import json
print(json.dumps(out,indent=2))
