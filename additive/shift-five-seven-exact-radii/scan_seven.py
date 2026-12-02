"""Direct exact signed-unit radii for the seven specified shift-seven systems."""
from math import gcd
import json


HEADS=((1,2,4),(1,6,4),(1,6,12),(3,2,4),(3,6,4),(3,10,4),(5,2,4))


def row(n):
    P=1<<n
    N=P+7
    best=N
    att=[]
    def centered(a):
        x=a%N
        return min(x,N-x)
    for u in range(1,N//2+1):
        if gcd(N,u)>1:
            continue
        y=top=centered(8*u)
        for _ in range(n-4):
            y=min(2*y,N-2*y)
            top=max(top,y)
        if top>best:
            continue
        d={i:centered(i*u) for i in (1,2,3,4,5,6,10,12)}
        for i,head in enumerate(HEADS):
            r=max(top,*(d[j] for j in head))
            if r<best:
                best=r
                att=[]
            if r==best:
                att.append((u,i))
    return dict(n=n,N=N,best=best,attainers=att)


if __name__=='__main__':
    print(json.dumps([row(n) for n in range(4,21)],indent=2))
