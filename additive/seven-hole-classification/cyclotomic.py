"""Exact checks for the odd heptagon and cyclotomic reconstruction steps."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import gcd
import json

def trim(f):
    while f and not f[-1]:f.pop()
    return f

def divide(f,g):
    a=trim(f[:]); q=[0]*max(0,len(a)-len(g)+1)
    while len(a)>=len(g):
        j=len(a)-len(g); c=a[-1]; q[j]=c
        for i,x in enumerate(g):a[i+j]-=c*x
        trim(a)
    return trim(q),a

@cache
def phi(m):
    f=[-1]+[0]*(m-1)+[1]
    for d in range(1,m):
        if m%d==0:f,rem=divide(f,phi(d)); assert not rem
    return f

def odd_torsion(counts):
    order=105; poly=phi(order)
    sums=[]
    for j in range((order+1)//2):
        a=[0]*order;a[j]+=1;a[-j%order]+=1
        _,r=divide(a,poly)
        sums.append(r+[0]*(len(poly)-1-len(r)))
    zeros=[]
    for i,j,k in combinations_with_replacement(range(len(sums)),3):
        a,b,c=sums[i],sums[j],sums[k]
        if all(x+y+z+(t==0)==0 for t,(x,y,z) in enumerate(zip(a,b,c))):
            zeros.append((i,j,k))
        counts['singular_torsion_triples']+=1
    assert zeros==[(15,30,45)]

def mu(n):
    p=2; ans=1
    while p*p<=n:
        if n%p==0:
            n//=p;ans=-ans
            if n%p==0:return 0
        p+=1
    return -ans if n>1 else ans

def coeffs(shape):
    B=max(shape); f=[0]*(2*B+1)
    f[B]=1
    for x in shape:f[B+x]=f[B-x]=1
    out=Counter()
    # All seven listed models factor completely within these small orders.
    for d in range(2,96):
        while len(f)>=len(phi(d)):
            q,r=divide(f,phi(d))
            if r:break
            f=q
            for j in range(1,d+1):
                if d%j==0:out[j]+=mu(d//j)
    assert f==[1] and sum(out.values())==0
    return {j:c for j,c in out.items() if c}

def signed(x,N):return min(x%N,(-x)%N)

def models(counts):
    shapes=set()
    def perturb(n,previous=(),s=0):
        if not n: yield previous;return
        for x in range(s,3):
            yield from perturb(n-1,previous+(x,),s+x)
    for n in range(7,15):
        N=(1<<n)+7
        per_rank=set()
        for p in perturb(n):
            A=[(1<<i)+x for i,x in enumerate(p)]
            S={0}
            for a in A:
                shifted={(z+a)%N for z in S}
                assert not S&shifted
                S|=shifted
            H={(b-sum(A)*((N+1)//2))%N for b in range(N) if b not in S}
            assert len(H)==7
            # Scaling by 2 to the number of perturbed high bits gives a
            # bounded circle profile; minimize the radius among a few scales.
            lastbits=sum(bool(x) for x in p)
            scale=1<<lastbits
            shape=tuple(sorted({signed(x*scale,N) for x in H}-{0}))
            assert len(shape)==3
            c=coeffs(shape)
            b=Counter(signed(scale*a,N) for a in A)
            delta=Counter(signed(2*x,N) for x in b)
            delta.subtract(b)
            expected=Counter()
            for j,val in c.items():expected[signed(j,N)]+=val
            assert delta==expected
            per_rank.add(shape);counts['exact_coin_boundary_laws']+=1
        assert len(per_rank)==7
        if shapes: assert shapes==per_rank
        shapes=per_rank
    return sorted(shapes)

def main():
    counts=Counter()
    odd_torsion(counts)
    found=models(counts)
    print(json.dumps({'checks':dict(counts),'seven_model_profiles':found},indent=2))
if __name__=='__main__':main()
