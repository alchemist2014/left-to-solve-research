"""Algebraic certificates for the torsion and component steps of the five-hole argument."""
from collections import Counter
from itertools import combinations
from math import gcd
import json

def trim(f):
    while f and not f[-1]:f.pop()
    return f

def divmod_monic(a,b):
    a=trim(a[:]); q=[0]*max(0,(len(a)-len(b)+1))
    while len(a)>=len(b):
        d=len(a)-len(b); c=a[-1]; q[d]=c
        for i,x in enumerate(b):a[i+d]-=c*x
        trim(a)
    return trim(q),a

def phi(n):
    f=[-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d==0:
            f,r=divmod_monic(f,phi(d))
            assert not r
    return f

modulus=60
cycl=phi(modulus)
powers=[divmod_monic([0]*i+[1],cycl)[1] for i in range(modulus)]

def vanish(terms):
    v=[0]*(len(cycl)-1)
    for k,c in terms:
        for i,x in enumerate(powers[k%modulus]):v[i]+=c*x
    return not any(v)

def zero(a,b):
    return vanish([(0,1),(a,1),(-a,1),(b,1),(-b,1)])

def centered_holes(A,N):
    S={0}
    for a in A:
        shift={(s+a)%N for s in S}
        assert shift.isdisjoint(S)
        S|=shift
    h=sum(A)*(N+1)//2%N
    return frozenset((x-h)%N for x in range(N) if x not in S)

def main():
    torsion=[(a,b) for a in range(60) for b in range(60) if zero(a,b)]
    kinds=Counter(tuple(sorted((60//gcd(a,60),60//gcd(b,60)))) for a,b in torsion)
    assert kinds=={(5,5):8,(2,6):4,(3,4):8}
    valid=[]
    for q in range(2,11):
        for p in range(1,q):
            if gcd(p,q)!=1:continue
            inside=[(a,b) for a,b in torsion if (q*a-p*b)%60==0]
            assert all(not vanish([(a,p),(-a,-p),(b,q),(-b,-q)]) for a,b in torsion)
            if len(inside)==2*q:valid.append((p,q))
    assert valid==[(1,2),(1,3),(3,4)]
    counts={}
    for p,q in valid:
        local=Counter((q*a-p*b)%60 for a,b in torsion)
        counts[f'{p},{q}']={str(j):local[j] for j in (0,20,40)}
        assert local[20]<2*q and local[40]<2*q
    tests=0
    for n in range(3,16):
        N=2**n+5
        A=[1<<j for j in range(n)]
        for pert,(p,q) in zip(((0,0),(0,1),(1,1)),valid):
            B=A[:];B[-2]+=pert[0];B[-1]+=pert[1]
            holes=centered_holes(B,N)
            assert any(frozenset((0,(u*p)%N,(-u*p)%N,(u*q)%N,(-u*q)%N))==holes for u in range(1,N) if gcd(u,N)==1)
            tests+=1
    print(json.dumps({'cyclotomic_order':modulus,'exact_pairs_tested':3600,
        'torsion_type_counts':{str(k):v for k,v in kinds.items()},
        'slopes_surviving':valid,'characters_0_20_40':counts,
        'hole_witness_tests':tests},indent=2))

if __name__=='__main__':main()
