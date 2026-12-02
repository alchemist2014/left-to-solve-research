"""Verify the finite radius table as exact affine identities for all P>=256."""
from fractions import Fraction as F
from itertools import product
import json


class Line:
    def __init__(self,slope,constant=0):
        self.a,self.b=F(slope),F(constant)
    def __add__(self,other):
        if not isinstance(other,Line):
            other=Line(0,other)
        return Line(self.a+other.a,self.b+other.b)
    def __mul__(self,scalar):
        return Line(self.a*scalar,self.b*scalar)
    def __sub__(self,other):
        return self+other*(-1)
    def dominates(self,other):
        d=self-other
        return d.a>=0 and d.a*256+d.b>=0
    def signature(self):
        return [str(self.a),str(self.b)]


def envelope(lines,upper):
    for l in lines:
        if all(l.dominates(m) if upper else m.dominates(l) for m in lines):
            return l
    raise ArithmeticError('curves cross in the asserted range')


def center(L,N):
    for j,sgn in product(range(17),(-1,1)):
        d=(L-N*j)*sgn
        if d.dominates(Line(0)) and (N*F(1,2)).dominates(d):
            return d
    raise ArithmeticError('center changes branch in the asserted range')


def table():
    P=Line(1)
    N=P+7
    out=[]
    for parity in (0,1):
        for r in range(3):
            for z in range(-2,11):
                B=(1<<r)*z-7
                if abs(B)>3*(1<<r) or ((-1)**((parity-r)%2)+z)%3:
                    continue
                a=(P*F(1,1<<r)+z)*F(1,3)
                lam=(a+N*((3*z)%8))*F(1,8)
                eps=int((-1)**((parity-4-r)%2)*B<0)
                tail=(N+P*F(abs(B),1<<(4+r+eps)))*F(1,3)
                head={x:center(lam*x,N) for x in (1,2,3,4,5,6,10,12)}
                families=((1,2,4),(1,6,4),(1,6,12),(3,2,4),(3,6,4),(3,10,4),(5,2,4))
                family=[envelope([tail]+[head[x] for x in h],True) for h in families]
                best=envelope(family,False)
                out.append(dict(parity=parity,r=r,z=z,B=B,head_branch=(3*z)%8,
                                radius_coefficients=best.signature(),
                                individual_coefficients=[l.signature() for l in family]))
    assert len(out)==13
    return out


if __name__=='__main__':
    print(json.dumps(table(),indent=2))
