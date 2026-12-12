"""Exact arithmetic checks for rational phase splicing; Python >=3.9, stdlib."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd
import json


def phase(x):
    return x % 1


def crtscale(a, b, width):
    # s = 1 + a^width * j ; a^(width+1)*j = b-a (mod b^width).
    B = b**width
    j = ((b-a) * pow(a**(width+1), -1, B)) % B
    return 1 + a**width * j


def product(f, g):
    h = [0] * (len(f)+len(g)-1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            h[i+j] += x*y
    return tuple(h)


def divide(f, g):
    # Exact monic long division in Z[x] using increasing coefficient order.
    r = list(f)
    q = [0] * max(0, len(f)-len(g)+1)
    for i in reversed(range(len(q))):
        q[i] = r[i+len(g)-1]
        for j, y in enumerate(g):
            r[i+j] -= q[i]*y
    return tuple(q), any(r)


@lru_cache(None)
def phi(n):
    result = tuple([-1]+[0]*(n-1)+[1])
    for d in range(1,n):
        if n%d==0:
            result, bad = divide(result, phi(d))
            assert not bad
    return result


def multiplicity(f, angle):
    # Degree(phi(n)) can exceed the test polynomial. For the finitely many
    # actually tested orders below, build it only if it occurs as a factor.
    n = angle.denominator
    if n not in polynomial_orders:
        return 0
    factor = phi(n)
    order = 0
    while len(f)>=len(factor):
        f,bad=divide(f,factor)
        if bad:
            break
        order+=1
    return order


phase_cases=0
tail_orders=0
for b in range(2,13):
    for a in range(b+1,16):
        if gcd(a,b)!=1:
            continue
        r=Fraction(a,b)
        for J in range(2,8):
            s=crtscale(a,b,J)
            assert (s-1)%a**J==0 and (a*s-b)%b**J==0
            assert gcd(s,a)==1 and s%b==0 and gcd(s//b,b)==1
            for t in range(-J,J+1):
                target=r**(t if t<=0 else t-1)
                assert phase(s*r**t)==phase(target)
                phase_cases+=1
            for t in (J+1,J+2,2*J,-J-1,-J-2,-2*J):
                order=(s*r**t).denominator
                assert order==(a**(-t) if t<0 else b**(t-1))
                tail_orders+=1

# The original order profile is a sum of translated nonnegative profiles.
# One can realize it exactly on the geometric orbit by an integral polynomial.
r=Fraction(3,2)
output=[]
for E,atoms in [((0,1),{-2:1,0:1,2:1}),((0,2),{-1:1,1:1,2:1,3:1}),((0,1,3),{-1:1,1:1,2:2})]:
    original=Counter()
    for u,w in atoms.items():
        for e in E:
            original[u-e]+=w
    assert original[0]==1 and min(original)<0<max(original)
    assert sum(original.values())%len(E)==0
    polynomial_orders={(r**t).denominator for t in original}
    f=(1,)
    for t,k in original.items():
        for _ in range(k):
            f=product(f,phi((r**t).denominator))
    J=max(3,max(original)+2,-min(original)+2)
    s=crtscale(3,2,J)
    old={t:v for t in range(-J-1,J+2) if (v:=multiplicity(f,phase(r**t)))}
    new={t:v for t in range(-J-1,J+2) if (v:=multiplicity(f,phase(s*r**t)))}
    assert old==original
    assert new=={**{t:v for t,v in old.items() if t<=0},**{t+1:v for t,v in old.items() if t>=0}}
    assert sum(new.values())==sum(old.values())+1
    assert sum(new.values())%len(E)==1
    # Outside the checked window orders grow; none belongs to the constructed
    # polynomial's finite set of cyclotomic orders (no floating-point test).
    assert 3**J>max(polynomial_orders) and all(n<2**J or gcd(n,2)==1 for n in polynomial_orders)
    output.append(dict(exponents=E,width=J,scale=s,degree=len(f)-1,base_profile=old,spliced_profile=new,original_sum=sum(old.values()),spliced_sum=sum(new.values())))
print(json.dumps(dict(exact_phase_comparisons=phase_cases,exact_tail_orders=tail_orders,polynomials=output),indent=2))
