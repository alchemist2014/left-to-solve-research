"""Exact weighted four-variable counts and exceptional-fiber tests for three families."""
from collections import Counter
from itertools import product
from math import gcd
import json
from check import bose_field
from singer_fields import Field

WEIGHTS = ((1,1),(1,2),(2,2),(3,1),(2,3),(4,6),(7,3))


def bose(q):
    add, powers, logs = bose_field(q)
    v=len(powers)
    neg=[row.index(0) for row in add]
    def sub(x,y):return tuple(add[a][neg[b]] for a,b in zip(x,y))
    def conj(i):return powers[q*i%v]
    line=[i for i,z in enumerate(powers) if sub((1,0),z)==conj(i)]
    ends={}
    for i in range(v):
        d=sub(powers[i],conj(i))
        if d!=(0,0):
            ends[i]=(logs[sub((1,0),conj(i))]-logs[d])%v
    return v,line,ends


def ruzsa(p):
    v=p*(p-1)
    g=next(a for a in range(1,p) if len({pow(a,i,p) for i in range(p-1)})==p-1)
    line=[i for i in range(v) if i%p==pow(g,i,p)]
    mark={i%p:i for i in line}
    ends={}
    for d in range(v):
        h=pow(g,d,p)
        if h!=1 and d%p:
            w=d*pow(h-1,-1,p)%p
            ends[d]=mark[w]
    return v,line,ends


def singer(q):
    f=Field(q)
    add,mul=f.add,f.mul
    neg=[r.index(0) for r in add]
    zero=(0,0,0)
    def sub(x,y):return tuple(add[a][neg[b]] for a,b in zip(x,y))
    def plus(x,y):return tuple(add[a][b] for a,b in zip(x,y))
    def canonical(z):
        k=next(c for c in z if c)
        inv=mul[k].index(1)
        return tuple(mul[inv][c] for c in z)
    v=q*q+q+1
    for a,b,c in product(range(1,q),range(q),range(q)):
        if any(mul[mul[x][x]][x]==add[a][add[mul[b][x]][mul[c][mul[x][x]]]] for x in range(q)):
            continue
        powers=[];logs={}
        pos=(1,0,0)
        while pos not in powers:
            index=len(powers)
            powers.append(pos)
            logs.setdefault(canonical(pos),index)
            u,y,z=pos
            pos=mul[a][z],add[u][mul[b][z]],add[y][mul[c][z]]
        if len(logs)==v:
            break
    else:raise AssertionError("no projective generator")
    def power(i):return powers[i%len(powers)]
    line=[i for i in range(v) if plus(plus(power(i),power(q*i)),power(q*q*i))==zero]
    ends={d:logs[canonical(sub(power(q*d),power(q*q*d)))] for d in range(1,v)}
    return v,line,ends


def run(family,q):
    v,line,ends={'singer':singer,'ruzsa':ruzsa,'bose':bose}[family](q)
    by_subtraction={(w-z)%v:z for z,w in product(line,repeat=2) if w!=z}
    assert ends==by_subtraction
    lifts=offsets=total=bad_fibers=0
    rep=lambda s: (s-1)%v+1
    units=sorted({1,v-1,next((a for a in range(2,v) if gcd(a,v)==1),1)})
    for A,B in WEIGHTS:
        zeros=Counter((A*i+B*j)%v for i,j in product(line,repeat=2))
        if family!='ruzsa' or q>max(A,B):
            assert max(zeros.values())<=(A+B)**2
            bad_fibers+=v
        for a,b in product(units,sorted({0,v//2,v-1})):
            points={i:rep(a*i+b) for i in line}
            direct=Counter(A*x+B*y+z-w for x,y,z,w in product(points.values(),repeat=4))
            field=Counter()
            for i,j in product(line,repeat=2):
                s=A*points[i]+B*points[j]
                # The zero cyclic difference has |line| diagonal representations.
                field[s]+=len(line)
                for d,k in ends.items():
                    z=points[k]
                    w=rep(a*(k+d)+b)
                    field[s+z-w]+=1
            assert field==direct
            offsets+=(A+B+2)*(v-1)+1
            total+=len(line)**4
            lifts+=1
    return dict(family=family,q=q,group_order=v,lifts_and_weight_pairs=lifts,ordinary_offsets=offsets,
                directly_enumerated_quadruples=total,weighted_zero_fibers_checked=bad_fibers)


if __name__=='__main__':
    data=[run(f,q) for f,orders in [('singer',(2,3,4,5,7,8)),('bose',(2,3,4,5,7,8,9)),
                                     ('ruzsa',(3,5,7,11,13))] for q in orders]
    print(json.dumps(data,indent=2))
