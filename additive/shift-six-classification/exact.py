"""Unrestricted direct subset-sum enumeration, counting every ordinary sign lift."""
from math import gcd
from collections import Counter
import json

def counts(n):
    mod=2**n+6
    half=mod//2
    mask=(1<<mod)-1
    found=Counter()
    def extend(a,left,sums,odd,has_kernel):
        if not left:
            found['kernel' if has_kernel else f'odd_{odd}']+=2**(n-int(has_kernel))
            return
        for c in range(a,half+2-left):
            shifted=((sums<<c)&mask)|(sums>>(mod-c))
            if shifted&sums: continue
            extend(c+1,left-1,sums|shifted,odd+(c%2),has_kernel or c==half)
    extend(1,n,1,0,False)
    phi=sum(gcd(x,half)==1 for x in range(1,half))
    return dict(rank=n,modulus=mod,ordinary_counts=found,total=sum(found.values()),
                eventual=2**(n-1)*half*phi)

print(json.dumps([counts(n) for n in range(2,8)],indent=2))
