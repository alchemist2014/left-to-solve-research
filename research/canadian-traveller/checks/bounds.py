"""Exact rational certificate for the two bounds and the mixed-cap constants."""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path


def log_interval(z, n=12):
    """Use nonnegative powers of w=(z-1)/(z+1) for log(z)=2 atanh(w)."""
    if type(z) is not F or z<=1 or n<1:
        raise ValueError("expected a rational argument above one")
    w=(z-1)/(z+1)
    lo=2*sum(w**i/i for i in range(1,2*n,2))
    return lo,lo+2*w**(2*n+1)/((2*n+1)*(1-w*w))


def outward(x,y,places=16):
    scale=10**places
    def decimal(a):
        v,w=divmod(a,scale)
        return f"{v}.{w:0{places}d}"
    return [decimal((x*scale)//1),decimal(-((-y*scale)//1))]


def verify():
    if not __debug__:
        raise RuntimeError("run without -O")
    q,p,c,u,low,late,xi,R,H = (F(v,1000) for v in (247,753,693,307,892,248,138,355,448))
    m=F(177,256)
    n=1-m
    alpha=c-xi
    top=u+xi+2*q
    a=F(9,4)
    B=F(14371,65536)
    count=16384
    assert p+q==1 and c+u==1 and low==2*c-2*q
    assert q<late and p+1-low<low
    assert 2*q-low+p==R and q+(2*q-H)<R<H<2*q
    assert m*u<=n*c and n*u<=m*xi
    assert alpha>2*q and c-R>=u
    assert alpha-late>=u and 2*alpha-R-H>=u and 3*alpha-R-4*q>=u
    assert 1+q<=2*c and top-low==F(47,1000)
    assert m/n<=a and a*(top-low)<min(1-low,c-2*q)
    assert c-2*m*q>F(351,1000)>m*(u+xi)
    assert c-late==u+xi and 1-2*q>=u+xi and c-q>=u+xi
    gap=u+xi-(c-2*q)
    assert gap==F(246,1000)<m*min(c-late,low-2*q,2*c-4*q)
    assert low/2-q+F(1,2)==F(699,1000)>u+xi
    assert F(3,2)*q<alpha and 2*q<c/p
    lo,hi=log_interval(1/p)
    assert lo>F(1,4)>F(2,count)
    margin=B*lo-(1-B)*(1-c/p)
    assert margin>F(2639,10**10)
    def slope(ell):
        return 2*(B+(1-B)*(c/p)*(1-p)/ell)
    def additive(ell):
        return B+(1-B)*((1/p-1)/ell+(4*(1-c)+2*(1/p-1))/count)
    assert slope(lo)<F(1689731856,10**9)<F(1689732,10**6)
    assert additive(lo)<F(112209,10**5)<F(1123,1000)
    a0,b0=log_interval(F(4,3))
    assert F(5,3)<1/(2*b0)<1/(2*a0)<F(173803,10**5)
    return dict(log=outward(lo,hi),coin_margin_lower=str(margin),
                slope=outward(slope(hi),slope(lo)),
                additive_ceiling=outward(additive(hi),additive(lo)),
                quarter_slope=outward(1/(2*b0),1/(2*a0)))


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--output",type=Path)
    dest=cli.parse_args().output
    result=json.dumps(verify(),indent=2,sort_keys=True)
    print(result)
    if dest:
        dest.write_text(result+"\n")
