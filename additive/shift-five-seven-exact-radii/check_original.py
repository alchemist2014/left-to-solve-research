"""Optimize centered radii by scanning rotations of the original high-bit perturbations."""
from math import gcd
import json


def originals(n, shift):
    # CGKL Appendix A.1; reversed recursion enumerates all permissible top perturbations.
    limit=(shift-3)//2
    completed=[]
    def visit(errors):
        if len(errors)==n:
            completed.append(tuple((1 << i)+e for i,e in enumerate(errors)))
            return
        for e in range(sum(errors),limit+1):
            visit(errors+[e])
    visit([])
    return completed


def predicted(n,t):
    p=1<<n
    if t==5:
        if n%2:
            a,b=17*p+80,48
        elif n%6==4:
            a,b=19*p+80,48
        else:
            a,b=35*p+160,96
    elif n%2==0:
        a,b=17*p+112,48
    elif n%6==5:
        a,b=35*p+224,96
    else:
        a,b=67*p+448,192
    assert a%b==0
    return a//b


def solve(n,t):
    m=(1<<n)+t
    systems=originals(n,t)
    best=m
    witnesses=[]
    trials=0
    for u in range(1,(m+1)//2):
        if gcd(u,m)!=1:
            continue
        for row in systems:
            trials+=1
            largest=0
            for g in row:
                val=u*g % m
                largest=max(largest,min(val,m-val))
                if largest>best:
                    break
            if largest<best:
                best=largest
                witnesses=[]
            if largest==best:
                witnesses.append((u,row[-3:]))
    assert best==predicted(n,t)
    return {'n':n,'shift':t,'tested':trials,'min':best,'witness_count':len(witnesses)}


if __name__=='__main__':
    print(json.dumps([solve(n,t) for n in range(5,17) for t in (5,7)],indent=2))
