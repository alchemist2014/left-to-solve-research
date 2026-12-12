"""Full-coordinate rational fallback, including every system singular modulo 1009."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import lcm,gcd
import json
def kernel(n, equations):
    """Return an integral basis over Q of the homogeneous solution space."""
    pivots = []
    free = set(range(n))
    for row in equations:
        v = list(map(Fraction, row))
        for j, u in pivots:
            if v[j]:
                v = [x - v[j] * y for x, y in zip(v, u)]
        if any(v):
            j = next(i for i in range(n) if v[i])
            free.remove(j)
            pivots.append((j, [x / v[j] for x in v]))
    basis = []
    for k in sorted(free):
        v = [0] * n
        v[k] = 1
        for j, u in reversed(pivots):
            v[j] = -sum(a*x for a,x in zip(u, v))
        den = lcm(*(x.denominator for x in v))
        sol = tuple(int(x*den) for x in v)
        assert all(sum(a*x for a,x in zip(row,sol)) == 0 for row in equations)
        basis.append(sol)
    return basis

def inspect(b, O, masks, totals, candidates):
    n=b+9
    g=(b+3)//2
    F=[i for i in range(n) if not (O>>i)&1]
    outside=[i for i in range(n) if (O>>i)&1]
    assert len(F)==b+5 and len(outside)==4
    def equation(i,j,m=None):
        p=[0]*n
        p[i]+=1
        p[j]+=1
        if m is not None:
            p[m]-=2
        return p
    eqs=[equation(i,j) for i,j in zip(F,reversed(F)) if i<j]
    for mask in masks:
        E=sorted(outside+[i for h,i in enumerate(F) if not (mask>>h)&1])
        assert len(E)==2*g+1
        eqs.extend(equation(i,j,E[g]) for i,j in zip(E,reversed(E)) if i<j)
    Y=kernel(n,eqs)
    totals['nullity_'+str(len(Y))]+=1
    if not Y:return
    cols=list(zip(*Y))
    if len(set(cols))<n:
        totals['equal']+=1
        return
    if any(tuple(-x for x in cols[j]) in cols for j in outside):
        totals['mate']+=1
        return
    if len(Y)!=1:
        raise AssertionError(('unresolved',b,O,masks,Y))
    z=Y[0]
    if z[0]>z[-1]:z=tuple(-x for x in z)
    if sorted(z)!=list(z):
        totals['order']+=1
        return
    scale=gcd(*(x-z[0] for x in z))
    A=tuple((x-z[0])//scale for x in z)
    counts=Counter(y-x for x,y in combinations(A,2))
    maximum=max(counts.values())
    h=min(d for d in counts if counts[d]==maximum)
    witness=tuple(x for x in A if x+h in A)
    assert len(witness)==maximum and (-2*z[0])%scale==0
    if maximum<=b:raise AssertionError(('possible failure',b,A,(-2*z[0])//scale))
    totals['max_difference_'+str(maximum)]+=1
    candidates.append(dict(A=A,s=(-2*z[0])//scale,h=h,starts=witness))

data={b:dict(totals=Counter(),witnesses=[]) for b in (7,9)}
seen=set()
for line in open('fallback.txt'):
    b,O,u,v,w=map(int,line.split())
    assert (b,O,u,v,w) not in seen
    seen.add((b,O,u,v,w))
    inspect(b,O,(u,v,w),data[b]['totals'],data[b]['witnesses'])
for line in open('counts.txt'):
    values = dict((key,int(num)) for key,num in (pair.split('=') for pair in line.split()))
    b = values.pop('b')
    assert values['full_rank']+values['fallback']==values['candidates']
    assert values['fallback']==sum(1 for case in seen if case[0]==b)
    data[b]['counts'] = values
assert all('counts' in case for case in data.values())
print(json.dumps(data,sort_keys=True,indent=2))
