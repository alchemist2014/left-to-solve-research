"""Direct centered-support enumeration, with independent orbit-fiber predictions."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd, prod
import json

def rotate(bits,shift,N):
    shift %= N
    return ((bits<<shift)&((1<<N)-1))|(bits>>(N-shift))

def subset_sums(A,N):
    out=1
    for x in A:
        other=rotate(out,x,N)
        if other&out: return 0
        out |= other
    return out

def signed(x,N):
    return min(x%N,(-x)%N)

def orbit(x,N):
    start=signed(x,N)
    places={start}
    t=signed(2*x,N)
    while t!=start:
        places.add(t)
        t=signed(2*t,N)
    return frozenset(places)

def indices(N):
    data={}
    for x in range(1,N//2+1):
        m=N//gcd(x,N)
        O=orbit(x,N)
        data.setdefault(m,set()).add(O)
    return data

def predict(A,N,blocks):
    S=set(A)
    return prod(len(classes) for m,classes in blocks.items()
                if any(O<=S for O in classes))

def max_predict(n,N,blocks):
    valid=[]
    for m,cl in blocks.items():
        h=len(next(iter(cl)))
        if m==2**h+1 and len(cl)>1:
            valid.append((m,h,len(cl)))
    best=1
    for size in range(1,len(valid)+1):
        for chosen in combinations(valid,size):
            M=prod(m for m,_,_ in chosen)
            H=sum(h for _,h,_ in chosen)
            if H>n or N%M or any(gcd(a[0],b[0])!=1 for a,b in combinations(chosen,2)): continue
            if N//M>=2**(n-H):
                best=max(best,prod(c for _,_,c in chosen))
    return best

def scan(n,N,counts):
    inv2=(N+1)//2
    data=indices(N)
    seen={}
    for A in combinations(range(1,N//2+1),n):
        S=subset_sums(A,N)
        counts['signed_candidates']+=1
        if not S: continue
        counts['injective_representatives']+=1
        # Translate instead of doubling support; this equivalently normalizes by the mean.
        C=rotate(S,-sum(A)*inv2,N)
        if C not in seen:
            seen[C]=[0,predict(A,N,data),sum(A),S]
        info=seen[C]
        assert info[1]==predict(A,N,data)
        t=(sum(A)-info[2])*inv2%N
        assert S>>t & 1 and rotate(S,-t,N)==info[3]
        info[0]+=1
    assert all(x[0]==x[1] for x in seen.values())
    assert max(x[0] for x in seen.values())==max_predict(n,N,data)
    counts['centered_supports']+=len(seen)
    counts['ambiguous_centered_supports']+=sum(x[0]>1 for x in seen.values())
    counts['modulus_rank_pairs']+=1

def test_twoblock(h,k,counts):
    m=2**h+1;r=2**k+1;N=m*r
    assert gcd(m,r)==1
    orbs=[sorted(indices(N)[t],key=lambda S:tuple(sorted(S))) for t in (m,r)]
    seen=set();center=original=None
    for a,b in product(*orbs):
        A=tuple(sorted(a|b))
        S=subset_sums(A,N)
        assert S.bit_count()==2**(h+k)
        C=rotate(S,-sum(A)*((N+1)//2),N)
        if center is None: center,original=C,S
        assert C==center and A not in seen
        seen.add(A)
    assert len(seen)==prod(map(len,orbs))
    counts['product_witness_representatives']+=len(seen)

def main():
    counts=Counter()
    for N in range(3,54,2):
        for n in range(1,6):
            if 2**n<=N:
                scan(n,N,counts)
    for h in range(4,8):
        test_twoblock(h,h+1,counts)
    print(json.dumps(dict(sorted(counts.items())),indent=2))

if __name__=='__main__':
    main()
