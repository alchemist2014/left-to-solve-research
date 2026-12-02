"""Verify completeness and all finite-field witnesses in the cutoff certificate."""
import json
from itertools import product
from pathlib import Path
from math import prod
from sympy import factorint, isprime

def product_two(matrix,other,ell):
    a,b,c,d=matrix; e,f,g,h=other
    return ((a*e+b*g)%ell,(a*f+b*h)%ell,(c*e+d*g)%ell,(c*f+d*h)%ell)

def matrix_power_trace(B,AC,n,ell):
    mat=((-B)%ell,(-AC)%ell,1,0)
    acc=(1,0,0,1)
    while n:
        if n%2: acc=product_two(acc,mat,ell)
        mat=product_two(mat,mat,ell)
        n//=2
    return (acc[0]+acc[3])%ell

def partitions(primes,slots):
    return {tuple(sorted(tuple(sorted(p for p,part in zip(primes,assignment) if part==j)) for j in range(slots)))
            for assignment in product(range(slots),repeat=len(primes))}

def check(record):
    checked=0; feasible=0;large=0;matrices=0
    for n in range(7,64):
        M=2**(n-1)+3
        pp={int(p):int(p**e) for p,e in factorint(M).items()}
        assert prod(pp.values())==M and all(isprime(p) for p in pp)
        bound=400*(n**2+3)
        row=record['ranks'][str(n)]
        if max(pp.values())>bound:
            assert 'reason' in row
            large+=1
            continue
        for even in [True,False]:
            possible={tuple(s for s in groups if s) for groups in partitions(pp,2 if even else 3)
                      if sum(map(bool,groups))>=2 and all(prod(pp[p] for p in g)<=bound for g in groups)}
            entries=[e for e in row['finite_tests'] if e['even_k']==even]
            assert possible=={tuple(tuple(g) for g in e['group_prime_bases']) for e in entries}
            feasible+=len(possible)
            for e in entries:
                a,b,ell,root,actual,expected=e['witness']
                assert all(isprime(v) for v in (a,b,ell)) and ell!=b and root%ell!=1 and pow(root,a,ell)==1
                groups=e['group_prime_bases']
                assert any(a in g for g in groups) and any(b in g for g in groups) and not any(a in g and b in g for g in groups)
                ans=1
                for i in range(a):
                    x=pow(root,i,ell); xi=pow(x,-1,ell)
                    A,B,C=(x+xi,2,x+xi) if even else (1+xi,x+xi,1+x)
                    tr=matrix_power_trace(B,A*C,b,ell)
                    ans=ans*(pow(A,b,ell)+pow(C,b,ell)-tr)%ell
                    matrices+=1
                assert actual==ans and expected==(6*pow(2,a+b-2,ell))%ell and ans!=expected
                checked+=1
    return dict(ranks=57,large_ranks=large,feasible_partitions=feasible,checked=checked,slice_traces=matrices)

if __name__=='__main__':
    import sys
    print(json.dumps(check(json.loads(Path(sys.argv[1]).read_text())),indent=2))
