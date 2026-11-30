"""Each term describes one independent contribution to the sum.
Signed branches include zero exactly once. Ordered copies use the same subscript ordering as OEIS.
"""
from dataclasses import dataclass
from itertools import count, combinations_with_replacement
from math import isqrt

@dataclass(frozen=True)
class Form:
    terms: tuple
    denominator: int = 1
    slope: int = 1
    intercept: int = 0


def power(k):
    return lambda x: x**k


def triangle(x):
    return x*(x+1)//2


def pen(x):
    return x*(3*x+1)//2


def ranged(f, start=0, signed=False, limit=None, predicate=None):
    """All functions used here are nondecreasing beyond the first term on each ray."""
    def generator(cap):
        for direction in ((1,-1) if signed else (1,)):
            initial = max(1,start) if direction==-1 else start
            for t in count(initial):
                x=direction*t
                if limit is not None and t>limit:break
                value=f(x)
                if value>cap:break
                if predicate is None or predicate(x):
                    yield value
    return generator


def pos(k): return ranged(power(k),1)
def nat(k): return ranged(power(k))
def scale(f,c): return lambda cap:(c*u for u in f(cap//c))
def exp(base,start=0,limit=None): return ranged(lambda t:base**t,start,limit=limit)
def smooth(p,q,shift=0):
    def generator(cap):
        for u in exp(p,shift)(cap):
            for v in exp(q)(cap//u):
                yield u*v
    return generator


def ordered(term,copies, exclude_all_zero=False):
    def generator(cap):
        vals=sorted(term(cap))
        for terms in combinations_with_replacement(vals,copies):
            s=sum(terms)
            if s<=cap and (not exclude_all_zero or s>0):yield s
    # Taking unrestricted independent variables preserves representability for identical terms.
    generator.independent=(term,)*copies if not exclude_all_zero else (term,lambda cap:(v for v in term(cap) if v!=0))
    return generator


def phi_square(cap):
    # phi(y^2)=y*phi(y) and phi(y)>=1, hence y<=cap.
    phi=list(range(cap+1))
    for p in range(2,cap+1):
        if phi[p]==p:
            for k in range(p,cap+1,p):
                phi[k]-=phi[k]//p
    return (y*phi[y] for y in range(1,cap+1) if y*phi[y]<=cap)


def prime(x):
    return x>=2 and all(x%i for i in range(2,isqrt(x)+1))


def prime_triangle(cap):
    for p in range(2,isqrt(2*cap)+3):
        if prime(p):
            for sign in (-1,1):
                value=p*(p+sign)//2
                if value<=cap:yield value


def F(*terms,den=1,slope=1,intercept=0):
    return Form(terms,den,slope,intercept)

q,c,h=nat(2),nat(3),nat(4)
tr=ranged(triangle)
pr=ranged(pen,signed=True)
p0=ranged(lambda t:t*(t+1))
oddpoly=ranged(lambda t:t*(3*t+2),signed=True)
def sqr(f):return lambda x:f(x)**2
def flo(k,d,start=0):return ranged(lambda t:t**k//d,start)
def poly(a,b,den=1,start=0,signed=False):return ranged(lambda t:t*(a*t+b)//den,start,signed)
def frac(den,left,right,slope=1,intercept=0):
    return F(*(scale(t,den) for t in left),*right,den=den,slope=slope,intercept=intercept)

forms={
'286885': F(q,scale(q,3),scale(q,54),slope=6,intercept=1),
'254629': F(q,p0,poly(4,1)),
'257109': F(ranged(lambda t:3*t*t,predicate=lambda t:t%3!=0),ordered(q,2)),
'260418': F(scale(h,4),scale(pos(2),4),pos(2),slope=12,intercept=5),
'262815': F(c,tr,ranged(pen)),
'262816': F(c,q,ranged(lambda t:t*(3*t-1)//2,1,True)),
'262827': F(q,c,h,scale(h,2)),
'262857': F(c,scale(c,2),q,scale(q,2)),
'262979': F(h,phi_square,pr),
'262982': F(h,phi_square,ranged(triangle,1)),
'262985': F(exp(2,1),phi_square,ranged(triangle,1)),
'263998': F(q,scale(q,2),prime_triangle),
'264025': F(q,poly(2,1),ranged(triangle,predicate=lambda z:prime(z) or prime(z+1))),
'266968': F(nat(5),h,pos(3),ranged(triangle,1)),
'267861': F(ranged(lambda t:2*t,limit=1),ordered(h,2,True),scale(h,2),scale(h,3),scale(h,4),scale(h,6)),
'270469': F(c,p0,poly(3,2,start=1,signed=True)),
'270488': F(q,p0,ranged(lambda t:t*(t*t+1))),
'270516': F(ranged(lambda t:t**3*(t+1)),tr,oddpoly),
'270533': F(ranged(lambda t:t**4+t**3),q,pr),
'270559': F(ranged(lambda t:t**4+t**3,1,True),q,ranged(triangle,1)),
'270566': F(h,pr,poly(7,1,2,signed=True)),
'270705': F(ranged(lambda t:t*t*pen(t),signed=True),ordered(pr,2)),
'270706': F(ranged(lambda t:t*t*triangle(t),1,True),pos(2),tr),
'270969': F(h,ordered(q,3)),
'271026': F(nat(7),h,c,pr),
'271076': F(nat(5),pos(4),c,scale(c,2),scale(c,3)),
'271099': F(ordered(c,2),ordered(scale(c,2),2),scale(c,3)),
'271106': F(nat(6),scale(c,3),pos(3),ranged(triangle,1)),
'271365': F(pos(2),c,h,nat(5),nat(6)),
'272979': F(q,scale(q,2),scale(c,3),scale(h,4)),
'273917': F(pos(2),scale(q,3),h,nat(5)),
'338686': F(nat(5),pos(2),flo(2,7,2)),
'338687': F(h,pos(2),flo(2,7,2)),
'338696': F(c,q,oddpoly),
'343384': F(flo(3,3,1),flo(3,4,1),flo(3,5,1),flo(6,6,1)),
'343387': F(q,flo(2,2,1),flo(4,8,1)),
'343391': F(pos(2),flo(2,4,1),flo(4,6,1)),
'343397': F(exp(2,1),flo(2,3,1),flo(2,4,1)),
'343411': F(pos(3),flo(3,2,1),flo(3,3,1),exp(2)),
'343460': F(nat(6),c,pr,exp(2,1)),
'343528': F(h,ranged(sqr(triangle)),tr,exp(2,1)),
'346643': F(q,scale(q,2),scale(h,3),scale(h,4)),
'347865': F(q,scale(q,2),h,scale(h,3)),
'348890': F(scale(h,5),h,ordered(q,2)),
'349246': F(nat(8),h,scale(h,2),scale(h,4),p0),
'349661': frac(2,[h,q],[q,exp(4)]),
'349942': frac(25,[h,q],[h,q]),
'349943': frac(9,[h],[h,ordered(q,2)]),
'349945': frac(5,[h,q],[h,q]),
'349956': frac(5,[q,scale(q,2)],[h,scale(h,4)]),
'349957': frac(60,[h,q],[q,scale(exp(16,limit=1),11)]),
'349992': frac(3,[h,q],[q,scale(exp(4,limit=1),2)]),
'350012': frac(2,[scale(h,4),q],[q,exp(4)]),
'350088': F(pos(2),h,scale(h,2),scale(h,4),scale(h,8)),
'350860': frac(81,[h],[h,ordered(q,2)]),
'352503': F(pos(3),scale(c,2),scale(c,4),scale(c,5),nat(6)),
'308566': F(q,p0,smooth(4,5)),
'308641': F(smooth(4,25),ordered(pr,2)),
'308644': F(smooth(9,25),pr,poly(7,1,2,signed=True)),
'308661': F(smooth(4,25,1),ordered(q,2),slope=12,intercept=5),
'308662': F(smooth(4,25),poly(3,1,signed=True),oddpoly),
'307981': F(c,scale(c,2),scale(c,3),ranged(lambda t:t*(t+1)*(t+2)//6)),
'306606': F(pos(2),ranged(sqr(triangle)),ranged(sqr(pen),signed=True),scale(ranged(sqr(pen),signed=True),2)),
'306614': F(pos(2),ranged(sqr(triangle)),ranged(sqr(pen),signed=True),ranged(lambda t:(t*(5*t+1)//2)**2,signed=True)),
'306690': F(h,ranged(sqr(triangle)),ranged(sqr(pen),signed=True),ranged(lambda t:(t*(5*t+1)//2)**2,signed=True),ranged(lambda t:(t*(9*t+1)//2)**2,signed=True)),
}
