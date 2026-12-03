"""Exact multiplier and coverage checks for normalized quadratic Bose–Chowla lines."""
from itertools import product
from math import gcd
import json
from singer_fields import Field


def extension(q):
    K=Field(q)
    add,mul=K.add,K.mul
    for A,B in product(range(1,q),range(q)):
        x=(1,0)
        orbit=[]
        used=set()
        while x not in used:
            used.add(x)
            orbit.append(x)
            c,d=x
            x=(mul[A][d],add[c][mul[B][d]])
        if len(orbit)==q*q-1 and x==(1,0):
            return orbit,{v:i for i,v in enumerate(orbit)},add
    raise ArithmeticError("primitive quadratic not found")


def check(q,p):
    powers,log,add=extension(q)
    v=q*q-1
    D={i for i,(x,y) in enumerate(powers) if
       (add[x][powers[i*q%v][0]],add[y][powers[i*q%v][1]])==(1,0)}
    assert len(D)==q and {p*x%v for x in D}==D
    theta=powers[1]
    conjugate=powers[q]
    neg=[next(b for b in range(q) if add[a][b]==0) for a in range(q)]
    delta=(add[theta[0]][neg[conjugate[0]]],add[theta[1]][neg[conjugate[1]]])
    transformed={(log[(add[theta[0]][t],theta[1])]-log[delta])%v for t in range(q)}
    assert transformed==D
    period=1
    while pow(p,period,v)!=1:
        period+=1
    assert p**period==q*q
    lifts=pairs=lags=0
    for a in range(1,min(12,v)):
        if gcd(a,v)!=1:
            continue
        for b in sorted({0,1,v//3,v//2,v-1}):
            S={(a*x+b)%v for x in D}
            den={(x-y)%v:y for x,y in product(S,repeat=2) if x!=y}
            assert set(den)=={r for r in range(v) if r%(q+1)}
            pos=lambda x:(x-1)%v+1
            positive={r for r,y in den.items() if pos(y+r)>pos(y)}
            assert len(positive)*2==len(den)
            for r,y in den.items():
                assert den[p*r%v]==(p*y+(1-p)*b)%v
                pairs+=1
            for j in range(period):
                l=pow(p,j,v)
                inv=pow(p,-j,v)
                count=sum(l*r%v in positive for r in positive)
                assert count==sum(inv*r%v in positive for r in positive)
                lags+=1
            lifts+=1
    return dict(q=q,p=p,marks=len(D),represented=len(D)*(len(D)-1),
                lifts=lifts,pair_transports=pairs,folded_lag_checks=lags)


if __name__=='__main__':
    print(json.dumps([check(q,p) for q,p in
                      [(2,2),(3,3),(4,2),(5,5),(7,7),(8,2),(9,3),(13,13),(16,2)]],indent=2))
