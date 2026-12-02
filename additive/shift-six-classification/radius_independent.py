"""Direct physical multipliers modulo 2^n+6 and affine rays at every rank parity."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd
import json


def row_forms(parity, j, r, z, P):
    M = P+3
    N = 2*M
    u = (2*P/(2**r)+z)/3
    B = (2**r)*z-6
    assert B
    last_positive = ((parity-j-1-r) % 2 == 0) == (B > 0)
    tail = (N+P*abs(B)/(2**(j+r+int(not last_positive))))/3
    double = 2*u if r else N-2*u
    head = [M-double]
    if j==2:
        head.append((M-u)/2 if 3*z%4==1 else (M+u)/2)
    return [u,tail]+head


def target(parity,P):
    return (Q(11,16) if parity else Q(3,4))*P+2


def check_rays():
    rows=[]
    for parity in (0,1):
        for j in (1,2):
            for r in range(3):
                for z in range(-3,10,2):
                    if (2**((parity-r)%2)+z)%3 or abs(Q(z)-Q(6,2**r))>2**(j-1):
                        continue
                    a,b=Q(64),Q(65)
                    vs=row_forms(parity,j,r,z,a)
                    ws=row_forms(parity,j,r,z,b)
                    candidates=[i for i in range(len(vs)) if vs[i]>=target(parity,a)
                                and ws[i]-vs[i]>=target(parity,b)-target(parity,a)]
                    assert candidates,(parity,j,r,z,vs,ws)
                    rows.append([parity,j,r,z,candidates[0]])
    return rows


def direct(n):
    P=2**(n-1)
    N=2*P+6
    M=N//2
    best=M
    seen=0
    for u in range(1,M+1,2):
        if gcd(u,M)>1:continue
        ys=[min(v,N-v) for i in range(n) if (v:=((2**i)*u)%N)]
        for j in (1,2):
            vals=ys[:n-j]
            for i in range(n-j,n):
                v=((2**i+1)*u)%N
                vals.append(min(v,N-v))
            best=min(best,max(vals));seen+=1
    # The one-odd class has optimum twice the published shift-three parent optimum.
    best=min(best,3*P//4+2)
    assert best==target(n%2,Q(P)),(n,best)
    return seen


if __name__=='__main__':
    print(json.dumps(dict(affine_ray_lower_certificates=check_rays(),
                          direct_normalized_model_and_unit_trials={n:direct(n) for n in range(7,18)}),indent=2))
