"""Exact cyclic correlations by direct graph addition for all listed primes."""
from collections import Counter
from itertools import product
import json


def sign_correlations(p):
    squares={x*x%p for x in range(1,p)}
    def eta(x):
        return 0 if x%p==0 else 1 if (x%p) in squares else -1
    U={(x*y%p,(x+y)%p) for x in range(1,p) for y in range(1,p)}
    group=list(product(range(1,p),range(p)))
    assert 2*len(U)==len(group)
    sign={(x,y):1 if (x,y) in U else -1 for x,y in group}
    for x,y in group:
        f=(y*y-4*x)%p
        assert sign[x,y]==eta(f)+(f==0)
    hist=Counter()
    for A,B in group:
        measured=sum(s*sign[(A*x)%p,(y+B)%p] for (x,y),s in sign.items())
        if A==1:
            estimate=len(group) if B==0 else 1-p
        elif B==0:
            estimate=(p-1)*((1+eta(-A))*eta(1-A)-1)
        else:
            estimate=1+eta(A)-(1+eta(-A))*eta(1-A)
        assert measured==estimate
        hist[measured]+=1
    return dict(prime=p,group_order=len(group),cyclic_correlations=len(group),
                sign_histogram=sorted(hist.items()))


if __name__=='__main__':
    print(json.dumps([sign_correlations(p) for p in [3,5,7,11,13,17,19,23,29,31]],indent=2))
