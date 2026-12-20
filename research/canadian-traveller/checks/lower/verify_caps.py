"""Exact algebra checks for the price cap and the two-arm variant."""
from fractions import Fraction as Q
import json


def cap(c,m):
    tau,s=Q(1,2),(1-c)/2
    A=(tau*tau-s*s)/2
    Y=A/(1-A)
    def f(x):
        return (1+Y)*x
    def F(x):
        return f(x)*x/2
    pts=[s+(tau-s)*j/m for j in range(m,-1,-1)]
    y=[F(x)-F(z) for x,z in zip(pts,pts[1:])]
    price=[Q(0)]
    for a,x in zip(y,pts):
        price.append(price[-1]+2*a/f(x))
    assert sum(y)==Y and price[-1]<c
    U=sum(a*d for a,d in zip(y,price[1:]))
    integ=sum((price[i+1]-price[i])*F(t)-2*y[i]*t
              for i,t in enumerate(pts[:-1]))
    direct=(Y-U+integ)/(1+Y)
    telescoped=(Y+price[-1]*F(s)-sum(2*a*t for a,t in zip(y,pts)))/(1+Y)
    assert direct==telescoped
    ideal=(1-(1-c)**3)/24
    assert ideal==Q(1,24)-s*s/2+2*s**3/3+c*s*s/2
    beta=s*s/2
    assert ideal==beta*c+Q(1,24)-beta+4*s*beta/3
    assert direct<=ideal
    assert ideal-direct<=A*c/m+(c-price[-1])*s*s/2
    return ideal


def twoarm(rho):
    gamma,a=rho/3,rho/18
    u=gamma*a
    g=a*(1-gamma)-2*a*a/gamma
    assert g-(1-rho)*u/rho==rho/54
    return g,2*(gamma+2)*a


def main():
    count=0
    for c in [Q(1,100),Q(1,3),Q(1,2),Q(9,10),Q(1)]:
        for m in [1,2,5,20,100]:
            cap(c,m)
            count+=1
        twoarm(c)
    g,err=twoarm(Q(1))
    assert g-err/32==Q(1,96)>Q(1,100)
    print(json.dumps(dict(caps=count,depth_two=str(g),finite_r=str(g-err/32)),indent=2))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    main()

