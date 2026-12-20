"""Rational checks of the stronger logarithmic coefficient.
No third-party packages, no floating-point operations in any bound.
"""
from fractions import Fraction as Q
import json


def parameters(B):
    rho = (B-1)/B
    Y = rho/(24-3*rho)
    return rho,Y


def ideal(B):
    rho,Y = parameters(B)
    # Integral of (1-2z) z (z+Y) on [0,1/2].
    area = Q(1,96)+Y/24
    return rho*area


def coarse(B,m,b):
    # Applied to (g-u/(B-1))/log(B), using log(B) <= B-1.
    rho,Y = parameters(B)
    numerator = ideal(B)-Y/m-Y*m/(b-1)
    assert numerator>0
    return numerator/((1+Y)*(B-1))


def mesh(B,m,b):
    assert B>1 and b>=m+1
    rho,Y = parameters(B)
    points = [Q(i,2*m) for i in range(m,-1,-1)]
    def f(z):
        return z*(z+Y)
    def F(z):
        return z**3/3 + Y*z*z/2
    y = [rho*(F(x)-F(z)) for x,z in zip(points,points[1:])]
    c = [Q(0)]
    for a,x in zip(y,points):
        c.append(c[-1]+2*a/f(x))
    assert sum(y)==Y and c[-1]<=rho
    u = sum(a*((b-1-(m-i))*c[i]+sum(c[i+1:]))/(b-1)
            for i,a in enumerate(y,1))
    assert 0<=u-sum(a*price for a,price in zip(y,c[1:]))<=rho*Y*m/(b-1)
    integral = Q(0)
    for i,(x,z) in enumerate(zip(points,points[1:]),1):
        # The minimum on this interval is attained by tier i.
        for t in (x,z):
            assert c[i]*f(t)-2*sum(y[:i])==min(
                w*f(t)-2*sum(y[:j]) for j,w in enumerate(c))
        integral += c[i]*(F(x)-F(z))-2*sum(y[:i])*(x-z)
    assert integral == sum(c[i+1]*a/rho-2*a*t for i,(a,t) in enumerate(zip(y,points)))
    exact = Y-u/rho+integral
    assert exact<=ideal(B)
    assert exact>=ideal(B)-Y/m-Y*m/(b-1)
    return exact


def composition(h,q,H,d,p,delta,g,a):
    # Compare a direct substitution in (C') to the expansion in Section 15.
    b=H-1+g-delta
    after=((q+d)*b+q*(h+a)*p+d*(2*q+1))/(q*p+d*(1+delta))
    gap=after-(h+a+b+d)
    formula=(-q*(b+d)*(p-1)+d*(q-h-a+1-d-delta*(h+a+b+d)))/(q*p+d*(1+delta))
    assert gap==formula


def main():
    checks=0
    for B in [Q(101,100),Q(11,10),Q(2),Q(7)]:
        for m in [1,2,3,5,15]:
            for b in [m+1,10*m,10**6]:
                mesh(B,m,b)
                checks+=1
    for j in range(1,100):
        composition(1000+j,1000-j,j+5,j,1+Q(1,j*j),Q(1,j),Q(5,j),Q(j,500))
    B=Q(101,100)
    rho,Y=parameters(B)
    bound=coarse(B,1000,10**6)
    assert bound==Q(100233566029,9784870215120)>Q(1,100)
    print(json.dumps({"composition_checks":99,"mesh_checks":checks,
                      "fixed":{"B":str(B),"Y":str(Y),"rho":str(rho),
                               "m":1000,"b":10**6,"bound":str(bound)},
                      "limiting_coefficient":"1/96"},indent=2))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    main()

