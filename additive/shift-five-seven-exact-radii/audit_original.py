"""Exact radius scan starting directly from the terminal perturbations."""
from math import gcd
import json

PROFILES = {5: [(), (1,), (1,1)],
            7: [(), (1,), (2,), (1,1), (1,2), (2,2), (1,1,2)]}

def formula(t,n):
    p=1<<n
    if t==5:
        if n==3: return 4
        if n%2: return (17*p+80)//48
        if n%6==4: return (19*p+80)//48
        return (35*p+160)//96
    if n==4: return 7
    if n%2==0: return (17*p+112)//48
    if n%6==5: return (35*p+224)//96
    return (67*p+448)//192

def radius(t,n):
    m=(1<<n)+t
    systems=[]
    for profile in PROFILES[t]:
        weights=[1<<j for j in range(n)]
        for j,inc in enumerate(profile):
            weights[n-len(profile)+j]+=inc
        systems.append(weights)
    best=m
    units=0
    for u in range(1,(m+1)//2):
        if gcd(m,u)!=1: continue
        units+=1
        for weights in systems:
            maximum=0
            for x in reversed(weights):
                r=x*u%m
                maximum=max(maximum,min(r,m-r))
                if maximum>=best: break
            best=min(best,maximum)
    assert best==formula(t,n), (t,n,best,formula(t,n))
    return dict(rank=n,modulus=m,radius=best,signed_units=units,profiles=len(systems))

print(json.dumps({t:[radius(t,n) for n in range(3 if t==5 else 4,17)] for t in (5,7)},indent=2))
