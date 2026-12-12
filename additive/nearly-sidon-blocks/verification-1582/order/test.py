"""Finite residue tests for the power-modulus digit replacement."""
from fractions import Fraction
from itertools import combinations, product
from math import factorial, gcd, prod
import json

def rows(indices,D):
    result=[]
    for j in indices:
        value=prod(Fraction(-k,j-k) for k in indices if k!=j)
        entries=[D*(int(i==j)-value)/i for i in indices]
        assert all(x.denominator==1 for x in entries)
        result.append([int(x) for x in entries])
    return result

def verify(h,q,p):
    D=factorial(q-1)
    assert gcd(p,D)==1
    L=p**h
    I=list(combinations(range(1,q+1),h))
    M=max(sum(map(abs,row)) for group in I for row in rows(group,D))
    v={i:sum(D**(h-1-j)*p**j*i**j for j in range(h)) % L for i in range(1,q+1)}
    full=(1<<L)-1
    for group in I:
        C=rows(group,D)
        for j,i in enumerate(group):
            assert (p*v[i]-sum(v[a]*C[k][j] for k,a in enumerate(group))) % L==0
        for signs in product((-1,1),repeat=h):
            mask=1
            for i,s in zip(group,signs):
                if mask==full:
                    break
                step=s*v[i]%L
                acc=0
                for x in range(p+M):
                    z=x*step%L
                    acc |= ((mask<<z)&full) | (mask>>(L-z))
                    if acc==full:
                        break
                mask=acc
            assert mask==full
    return dict(h=h,q=q,p=p,D=D,M=M,coefficients=p+M,modulus=L,covers=len(I)*2**h)

cases=[(3,3,7),(3,3,35),(3,3,69),(3,4,11),(3,4,25),(3,5,23),(4,4,13),(4,5,7),(5,5,7),(5,6,7)]
out=[verify(*args) for args in cases]
print(json.dumps(dict(signed_covers=sum(c['covers'] for c in out),
    targets=sum(c['modulus']*c['covers'] for c in out),cases=out),indent=2))
