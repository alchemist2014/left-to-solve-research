"""Rational comparisons and supporting planes for paper/oriented.tex.

All arithmetic is with integers and Fractions. Decimal string literals give
exact rational tangent points. Only final display values are rounded up.
"""
from fractions import Fraction as F
import json
from math import ceil

p, q, c = F(3,4), F(1,4), F(699051,2**20)
Z, alpha, tau = F(35,36), F(5,12), F(57143,100000)
u = n = 1-c
m = c
a_max, low, gain = 1-2*c+2*q, 2*c-2*q, 2*p*c-1
gamma, E, d = c/p, 1-c/p, 2*c/p-1
f, M, X = 1-tau, 2**29, (Z-c)/p


def log_bounds(r):
    assert 1<=r<=1/p
    w=F(r-1,r+1)
    low_sum=sum(2*w**i/i for i in range(1,25,2))
    return low_sum, low_sum+2*w**25/(25*(1-w*w))


def upward(value):
    v=ceil(value*10**12)
    assert v>=0
    return f"{v//10**12}.{v%10**12:012d}"


def margins():
    """Every named difference has to be strictly positive."""
    if not __debug__:
        raise RuntimeError("assertions required")
    i,j=F(599186,2**20),F(466034,2**20)
    b=c-2*q
    B=2*q-low+p
    r0=F(13,100)
    assert 3*j==2*m and alpha-q==F(1,6)
    assert (1-Z+q)/2>r0 and a_max<F(1,6)
    assert gain==m*(1-2*q)-u==F(1,2**21)
    assert b-n*(1-2*q)==gain and 2*b==u+2*gain
    result={
        "direct":2*(low-p)-a_max,
        "potential":b-a_max,
        "early detour":alpha-B,
        "residual prefix":F(1,3)-(u+B-alpha),
        "residual reverse":F(11,36)-(u+Z-low+q-alpha),
        "separation":2*alpha-u-2*q,
        "two goals":alpha-u,
        "interior":c-q-u,
        "protected reverse":alpha-(Z-p+q/2),
        "protected primary":alpha-3*q/2,
        "protected overrun":q/2-(2*q-alpha),
        "priority":c-(2*q+E),
        "priority overrun":F(1,2)-(2*q+E-alpha+q/2),
        "decision bonus":low/2+F(1,2)-q-(2*q-alpha)-(1-2*q),
        "validation":3*c/2-Z,
        "external":p-q-X,
        "small defined":p-X/p,
        "small enabled":Z-X/2-c,
        "small prefix":Z-3*X/2,
        "skip reserve":c-(F(1,6)+Z-1+2*q),
        "row margin":2*m*r0**2-(1-2*r0)*F(1,3)*(F(1,3)-2*r0),
        "recursive slope":1-2*m*m,
        "coin grid":2*gain/3-F(1,2**22),
        "attachment damage prefix":gamma-p-E,
        "attachment damage trial":gamma-2*q-E,
        "attachment damage reverse":gamma-(Z-p+q)-2*E,
        "validation credit":gamma-c-E,
        "priority pair":2*gamma-1-2*q-E,
        "proposal credit":m*(gamma-2*q)-(1+n)*E,
        "circular variation":1-2*u-(1+tau)*(1-Z),
        "root rounding":log_bounds(1/p)[0]-F(2,M)
    }
    for name,a,b0 in (("split",i,1-i),("chain",j,n)):
        result[name+" probability"]=tau-max(a,b0)/(a+b0)
        for delta in (F(0),q):
            result[f"{name} upstream {delta}"]=-(a*(u-delta)+b0*(Z-p+delta-c))
            result[f"{name} downstream {delta}"]=-(b0*(u-delta)+a*(alpha+delta/2-c))
    for k,value in result.items():
        assert isinstance(value,F) and value>0,(k,value)
    return result


def _plane(x0,y0,eta,beta,public,reserved):
    h0,z0=(x0+y0)/2,x0/y0
    assert p<=x0<y0<1 and y0>gamma and z0>d
    assert (h0<gamma)==reserved and h0!=gamma
    ell=log_bounds(1/p)[0]
    corr=(1/Z-1-log_bounds(1/Z)[0])/2
    assert corr>0
    shift_fee=2*(1-eta)/M
    additive=eta+(1-eta)*(q/(p*ell)+2*q/(p*M))
    extra=additive+eta-1 if reserved else 0
    a=3*beta/2-1
    assert 0<a<F(1,2)
    if public:
        off,on=beta*Z/p,(1+Z)/2
        assert gamma<off<on and Z<on
        small=beta*on+(1-beta)*off
    else:
        assert beta*Z-a*X>c and Z*(beta/p-1)>E and eta<(1-eta)*a
        small=beta*Z/p
    assert 2*q*small<1
    values={"small":2*(1-eta)*q*small/ell+shift_fee+extra}
    if public and not reserved:
        values["small"]+=2*eta*X

    # Positive coefficients permit upper logarithm bounds in every plane.
    U,V=log_bounds(y0/x0)[1],log_bounds(1/y0)[1]
    W=log_bounds(h0/(gamma*y0))[1] if reserved else V
    for label,x,y in (("p,p",p,p),("p,1",p,F(1)),("1,1",F(1),F(1))):
        at=x*(U/2-E)+y*(z0-d)/2
        bt=(y0-d)/2+y*(V/2-E)
        kt=((x+y)*W+y*(d-z0))/2+max(0,h0-gamma)
        enabled=at+tau*bt+f*kt+corr*(x+tau*y)
        disabled=tau*E+f*(y0-gamma)-E*x+f*V*y
        assert enabled>=0 and disabled>=0
        v=2*(1-eta)*(gamma*q+beta*enabled+(1-beta)*disabled)/ell
        values[label]=v+shift_fee+extra+(0 if reserved else 2*eta*x)
    maximum=max(values.values())
    if public:
        assert maximum<F("1.653207")
    else:
        assert maximum<F("1.643595") and additive<F("1.1361")
    values["maximum"]=maximum
    if not public:
        values["additive"]=additive
    return {k:upward(v) for k,v in values.items()}


def certificate():
    if not __debug__:
        raise RuntimeError("assertions required")
    out={"margins":{k:str(v) for k,v in margins().items()}}
    for name,x,y,public,reserved in (
        ("private",F(".83417517"),F(".94402431"),False,False),
        ("public",F(".89539788"),F(".96894044"),True,False),
        ("reserved",p,F(".90962307"),True,True)
    ):
        eta=F(56259 if public else 37361,2**18)
        beta=F(183501 if public else 223023,2**18)
        out[name]=_plane(x,y,eta,beta,public,reserved)
    return out


if __name__=="__main__":
    print(json.dumps(certificate(),sort_keys=True,indent=2))
