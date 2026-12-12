"""Independent coefficient and cone enumeration for the radius-nine search."""
from itertools import combinations, permutations, product
from math import gcd
from collections import Counter

def cross(x,y):
    return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))

def unit(x):
    g=gcd(*x)
    if not g:
        return x
    z=tuple(t//g for t in x)
    return max(z,tuple(-a for a in z))

def cones(h):
    # Intersect the plane with each wall of a closed order chamber.
    for i,j,k in permutations(range(3)):
        walls=[(i,j),(j,k),(k,-1)]
        directions=set()
        for p,q in walls:
            normal=tuple(int(z==p)-int(z==q) for z in range(3))
            x=unit(cross(h,normal))
            if x[i]>=x[j]>=x[k]>=0 and any(x):
                directions.add(x)
        if len(directions)==2:
            x,y=sorted(directions)
            z=tuple(a+b for a,b in zip(x,y))
            if z[i]>z[j]>z[k]>0:
                yield (x,y)

def families():
    # e=0 when b is zero; e=1 when a is zero.
    for first,second,last in permutations(range(3)):
        def indicator(s):
            return tuple(int(i in s) for i in range(3))
        rays=(indicator([first]),indicator([first,second]),(1,1,1))
        for e in (0,1):
            yield (0,e,*rays)
    # Coefficients of p,q,r in the central normalization, zero coefficient
    # filled in to put the sum of the four coefficients equal to zero.
    relations=set()
    for x,y,z in product(range(-9,10),repeat=3):
        t=-x-y-z
        if (x,y,z)<=(0,0,0) or gcd(x,y,z)!=1 or t%2:
            continue
        if 6<=sum(map(abs,(t,x,y,z)))<=18:
            relations.add((x,y,z))
    assert len(relations)==510
    quotient=set()
    for x,y,z in relations:
        t=-x-y-z
        for e,a,b in [(0,x,t),(1,t,x)]:
            h=(y+z,-a,z)
            for r,s in cones(h):
                quotient.add((1,e,r,s,(0,0,0)))
    yield from sorted(quotient)
    # Cross in label coordinates, then translate to gap coordinates.
    concrete=set()
    for left,right in combinations(sorted(relations),2):
        p,q,r=cross(left,right)
        if q<0:
            p,q,r=-p,-q,-r
        if not p<q<r or not q or not p:
            continue
        g=gcd(p,q,r)
        p,q,r=p//g,q//g,r//g
        if not (p%2 and q%2 and r%2):
            continue
        if p==-q or p==-r or p+r==2*q:
            continue
        vuw=(q-p,p,r-q) if p>0 else (q,-p,r-q)
        concrete.add((2,int(p>0),vuw,(0,0,0),(0,0,0)))
    yield from sorted(concrete)
if __name__=='__main__':
    rows=list(families())
    assert Counter(t[0] for t in rows)=={0:12,1:1200,2:4946}
    for kind,e,x,y,z in rows:
        print(kind,e,*x,*y,*z)
