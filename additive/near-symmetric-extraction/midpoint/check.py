"""Single-deletion test from unordered sums alone, with and without a midpoint."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from json import dumps

def audit(span):
    counts=Counter()
    failures=[]
    for bits in range(1 << span):
        A=[0]+[i+1 for i in range(span) if bits >> i & 1]
        caps=max(Counter(y-x for x,y in combinations(A,2)).values(),default=0)
        reps=Counter(x+y for x,y in combinations_with_replacement(A,2))
        # If the center is present and m=1 then k=n-(2g+1).
        # If absent, k=n-(2g+2). The cap inequality bounds g below.
        for s,r in reps.items():
            g=r-1
            if g<1:continue
            center=(s%2==0 and s//2 in A)
            k=len(A)-2*r+int(center)
            b=2*g+1-k
            if k<1 or caps>b:continue
            counts['midpoint' if center else 'absent']+=1
            F=[x for x in A if s-x in A]
            assert len(A)-len(F)==k
            for x in F:
                B=[a for a in A if a!=x]
                if max(Counter(i+j for i,j in combinations_with_replacement(B,2)).values())<=g:
                    break
            else:
                failures.append([A,s,k,b,g])
                assert not center and k>=2 and k+1<=b<=k*k+1
    return dict(sets=1 << span,span=span,eligible=counts,failures=failures)
print(dumps(audit(18),sort_keys=True,indent=2))
