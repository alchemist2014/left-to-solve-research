"""Certify all 10,395 labeled matchings, without an orbit quotient."""
from itertools import combinations
from math import gcd
from functools import reduce
import json


def matchings(points):
    if not points:
        yield ()
        return
    i, *rest = points
    for j in rest:
        for tail in matchings([k for k in rest if k != j]):
            yield ((i,j),)+tail


def det(a):
    # Fraction-free Bareiss with row exchanges.
    n=len(a)
    t=[row[:] for row in a]
    den=sign=1
    for k in range(n-1):
        pivot=next((i for i in range(k,n) if t[i][k]),None)
        if pivot is None:
            return 0
        if k!=pivot:
            t[k],t[pivot]=t[pivot],t[k]
            sign=-sign
        v=t[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                t[i][j]=(v*t[i][j]-t[i][k]*t[k][j])//den
        den=v
    return sign*t[-1][-1]


def primitive(row):
    g=reduce(gcd,row,0)
    return [x//g for x in row] if g else row


def basis(rows):
    out=[]
    for row in rows:
        r=row[:]
        for col,b in out:
            if r[col]:
                r=primitive([b[col]*x-r[col]*y for x,y in zip(r,b)])
        if any(r):
            col=next(i for i,x in enumerate(r) if x)
            out.append((col,primitive(r)))
    return out


def coprime6(g):
    for prime in (2,3):
        while g and g%prime==0:
            g//=prime
    return g


def minors_gcd(mat, rank):
    g=0
    for ids in combinations(range(len(mat)),rank):
        for cols in combinations(range(5),rank):
            g=gcd(g,det([[mat[i][j] for j in cols] for i in ids]))
            if g and coprime6(g)==1:
                return g
    return g


def combine(a,b,t):
    return [x+t*y for x,y in zip(a,b)]


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def main():
    e=[[int(i==j) for i in range(5)] for j in range(5)]
    x=[e[0],e[1],[-1,-1,0,0,0]]
    y=[e[2],e[3],e[4],[0,0,-1,-1,-1]]
    obs=[combine(a,b,-1) for a in x for b in y]
    degeneracies = [combine(a,b,-1) for a,b in combinations(x,2)]
    degeneracies += [combine(a,b,s) for a,b in combinations(y,2) for s in (-1,1)]
    rank_hist={};tors={};survive=0
    for match in matchings(list(range(12))):
        mat=[combine(obs[i],obs[j],1) for i,j in match]
        bs=basis(mat)
        r=len(bs)
        rank_hist[r]=rank_hist.get(r,0)+1
        g=coprime6(minors_gcd(mat,r))
        if r==5:
            if g not in (1,5,7):
                g//=coprime6(minors_gcd(mat,4))
            assert g in (1,5,7),g
            tors[g]=tors.get(g,0)+1
            continue
        assert g==1
        if any(len(basis([b for _,b in bs]+[d]))==r for d in degeneracies):
            continue
        assert r==4
        b=[a for _,a in bs]
        v=primitive([(-1)**i*det([row[:i]+row[i+1:] for row in b]) for i in range(5)])
        assert all(dot(row,v)==0 for row in mat)
        shape=tuple(sorted(dot(a,v) for a in x)),tuple(sorted(dot(a,v) for a in y))
        assert shape in (((-6,2,4),(-7,-1,3,5)),((-4,-2,6),(-5,-3,1,7))),shape
        survive+=1
    assert sum(rank_hist.values())==10395
    print(json.dumps(dict(labeled_matchings=10395,ranks=rank_hist,
                          full_rank_prime_to_six_exponents=tors,
                          surviving_labeled_matchings=survive),indent=2))


if __name__=='__main__':
    main()
