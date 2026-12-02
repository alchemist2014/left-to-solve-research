"""Direct centered-doubling scans of three shift-five sign/unit families."""
from math import gcd
import json


def cent(x,N):
    r=x%N
    return min(r,N-r)


def row(n):
    N=(1<<n)+5
    best=[N]*3
    points=[[],[],[]]
    for a in range(1,N//2+1):
        if gcd(a,N)>1:
            continue
        y=cent(4*a,N)
        top=y
        for _ in range(n-3):
            y=min(2*y,N-2*y)
            top=max(top,y)
        values=[max(top,a,cent(2*a,N)),
                max(top,cent(3*a,N),cent(2*a,N)),max(top,a,cent(6*a,N))]
        for i,z in enumerate(values):
            if z<best[i]:
                best[i]=z
                points[i]=[]
            if z==best[i]:
                points[i].append(a)
    return dict(n=n,modulus=N,radii=best,attainers=points)


if __name__=='__main__':
    print(json.dumps([row(n) for n in range(3,19)],indent=2))
