"""Projective-plane cyclic difference set generator, from the earlier project verifier."""
from itertools import product


def singer(p):
    """Enumerate powers of x on the projective plane over the prime field."""
    v = p*p+p+1
    for a,b,c in product(range(1,p),range(p),range(p)):
        if any((i**3+c*i*i+b*i+a)%p==0 for i in range(p)):
            continue
        x,y,z = 1,0,0
        line = []
        for i in range(v):
            if z==0:
                line.append(i)
            x,y,z = -a*z%p,(x-b*z)%p,(y-c*z)%p
            if y==z==0:
                break
        if i+1==v:
            assert len(line)==p+1
            diffs = [(i-j)%v for i in line for j in line if i!=j]
            assert sorted(diffs)==list(range(1,v))
            return v,line
    raise ValueError(p)

