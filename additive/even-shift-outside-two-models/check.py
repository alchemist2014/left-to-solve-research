"""Independent exhaustive finite tests for even-shift three-coin interval extensions."""
from functools import lru_cache
from itertools import combinations
from math import gcd
import json

def incs(n,H):
    def visit(prefix,total):
        if len(prefix)==n:
            yield tuple(prefix)
            return
        for z in range(total,H):
            if len(prefix)<n-1 and total+z>=H: break
            yield from visit(prefix+[z],total+z)
    yield from visit([],0)

def specifications(t):
    H=t//2
    if t%4==0:
        h=t//4
        return [(c,h,H-1) for c in range(h+1,2*h) if c%2==0]
    if t==14:return [(6,5,6)]
    return [(c,c,H-2) for c in range(0,H-1,2) if 2*c>=H+2]

def canonical(A,n):
    units=[pow(y,-1,n) for y in A if gcd(y,n)==1]
    return min(tuple(sorted(min(x*u%n,(-x*u)%n) for x in A)) for u in units)

def sums(n,A):
    vals=1
    mask=(1<<n)-1
    for a in A:
        shifted=((vals<<a)&mask)|(vals>>(n-a))
        assert not (vals&shifted)
        vals|=shifted
    return vals

def main():
    ranks=systems=profiles=orbit_checks=0
    evidence={}
    for t in range(12,43,2):
        info=[]
        for n in range(7,16):
            M=1<<(n-3); N=8*M+t
            if M<=2*t:continue
            I={canonical([2**i+x for i,x in enumerate(p)],N) for p in incs(n,t//2)}
            profiles+=len(I)
            found=set()
            for c,d,z in specifications(t):
                A=[1<<i for i in range(n-3)]+[3*M+c,2*M+d,4*M+z]
                assert sums(N,A).bit_count()==1<<n
                assert sum(x%2 for x in A)>=2 and N//2 not in A
                key=canonical(A,N)
                assert key not in I and key not in found
                found.add(key)
                if N<1500:
                    src={min(x,N-x) for x in A}
                    stab={j for j in range(1,N) if gcd(j,N)==1
                          and {min(j*x%N,-j*x%N) for x in A}==src}
                    assert len(stab)==(4 if t%4==0 else 2)
                    orbit_checks+=1
                systems+=1
            info.append([n,len(found),len(I)])
            ranks+=1
        evidence[t]=info
    return dict(modulus_rank_pairs=ranks,explicit_exact_systems=systems,
                first_kind_classes_across_pairs=profiles,full_stabilizer_scans=orbit_checks,
                rank_fields=['rank','new_incompatible_classes','distinct_first_kind_classes'],
                ranks=evidence)
if __name__=='__main__': print(json.dumps(main(),indent=2))
