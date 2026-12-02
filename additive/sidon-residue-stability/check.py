"""Finite rational and integer checks for Fourier and residue stability."""
from collections import Counter
from itertools import combinations_with_replacement, product
from fractions import Fraction
from math import isqrt
import json


def singer(p):
    """Projective powers in F_p[x]/(x^3+c*x^2+b*x+a), for prime p."""
    v = p*p + p + 1
    for a,b,c in product(range(1,p),range(p),range(p)):
        if any((i**3+c*i*i+b*i+a)%p==0 for i in range(p)):
            continue
        x,y,z=1,0,0
        marks=[]
        for i in range(v):
            if z==0:
                marks.append(i)
            x,y,z=-a*z%p,(x-b*z)%p,(y-c*z)%p
            if y==z==0:
                break
        if i+1==v:
            assert len(marks)==p+1
            assert len({(i-j)%v for i in marks for j in marks if i!=j})==v-1
            return v,marks
    raise ValueError(p)


def sample(a,N,totals):
    n=len(a)
    r=Counter(x-y for x in a for y in a)
    sums=Counter(x+y for x,y in combinations_with_replacement(a,2))
    surplus=sum(v-1 for h,v in r.items() if h>0)
    T=n*(n+1)//2
    deficit=T-len(sums)
    energy=sum(v*v for v in r.values())
    assert 4*surplus<=energy-2*n*n+n<=4*max(sums.values())*deficit
    totals['parent_sets']+=1
    for H in range(1,N+1):
        M=N+2*H
        # Compare sum v_H(h)|r_f(h)| to the Fourier bound exactly (x M²H²).
        weighted=0
        for h in range(1-H,H):
            corr=M*M*r[h]-n*n*M-n*n*abs(h)
            if n<=3 and H<=3:
                def f(x):
                    return M*(x in a)-n*(1-H<=x<=N+H)
                assert corr==sum(f(x)*f(x+h) for x in range(1-H,N+H+1))
            weighted +=(H-abs(h))*abs(corr)
        # Multiply B by M²H²(N+H).
        Bscaled=((N+H-n*n)*M*M*H*H
                 +abs(M-n*n)*M*H*H*(N+H)
                 +2*(n-1+2*surplus)*M*M*H*(N+H)
                 +n*n*H**3*(N+H))
        assert weighted*(N+H)<=Bscaled
        # Sum f(x) i^(kx) in Gaussian integers with common denominator M.
        for k in (0,1,2,3):
            a0=a1=0
            for x in range(1-H,N+H+1):
                coeff=M*(x in a)-n
                z=k*x%4
                a0 += coeff*((z==0)-(z==2))
                a1 += coeff*((z==1)-(z==3))
            assert (a0*a0+a1*a1)*H*H <= (M+H)*weighted
            totals['exact_fourier_frequency_checks']+=1
        totals['weighted_kernel_checks']+=1
    for j,m in product(range(1,4),range(1,5)):
        bins=Counter(((x-1)*j//N,x%m) for x in a)
        L=((N+j-1)//j+m-1)//m
        sq=sum(v*v for v in bins.values())
        local_excess=sum(v-1 for h,v in r.items() if h>0 and h%m==0)
        for H in range(1,N+1):
            assert sq*H <= (L+H)*(H+n+2*local_excess)
            totals['localized_cell_scale_tests']+=1
        k=j*m
        num=sum(abs(v*k-n) for v in bins.values())+(k-len(bins))*n
        assert (k*sq-n*n)*k*k >= num*num
        residue=Counter(s%m for s in sums)
        ordered=Counter((x+y)%m for x in a for y in a)
        size=len(sums)
        tvnumer=sum(abs(residue[i]*n*n-ordered[i]*size) for i in range(m))
        # TV numerator has denominator 2*n²*size.
        assert tvnumer*T*n*(n+1) <= 2*n*n*size*(deficit*n*(n+1)+(n-1)*T)
        totals['residue_and_joint_partition_tests']+=1


def parity_example(q):
    v,marks=singer(q)
    for shift in range(v):
        marks=[(x+1)%v for x in marks]
        evens=[x for x in marks if x%2==0]
        if 2*len(evens)==q+1:
            break
    assert 2*len(evens)==q+1
    C=3*v+1
    k=isqrt(C)//2
    odd=sorted(x for x in marks if x%2)
    base=sorted(evens+odd[:k-len(evens)])
    A=[x+2 for x in base]+[C-x+2 for x in base]
    sums=Counter(x+y for x,y in combinations_with_replacement(A,2))
    assert len(A)==2*k and len(sums)==2*k*k+1
    assert {s for s in sums if sums[s]>1}=={C+4}
    assert sum(s%2==1 for s in sums)==4*len(evens)*(k-len(evens))
    return dict(prime=q,n=2*k,N=C+2,deficit=k-1,even_marks=2*len(evens),
                odd_sums=4*len(evens)*(k-len(evens)),occupied_sums=len(sums))


def check_profiles(q,totals):
    v,original=singer(q)
    for ell in (2,3,4,5,7):
        C=ell*((3*v+ell)//ell)
        k=isqrt(C)//2
        probs=[Fraction(9,8*ell)]+[Fraction(8*(ell-1)-1,8*ell*(ell-1))]*(ell-1)
        classes=[sorted(x for x in original if x%ell==r) for r in range(ell)]
        base=set()
        for r,items in enumerate(classes):
            base.update(items[:int(k*probs[r])])
        short=k-len(base)
        base.update(sorted(set(original)-base)[:short])
        assert len(base)==k
        folded={x+ell for x in base}|{C-x+ell for x in base}
        n=len(folded)
        assert n==2*k
        p=Counter(x%ell for x in base)
        freq=Counter(x%ell for x in folded)
        assert all(freq[r]==p[r]+p[-r%ell] for r in range(ell))
        assert sum(abs(Fraction(p[r],k)-probs[r]) for r in range(ell))<=2*Fraction(short,k)
        sums=Counter(x+y for x,y in combinations_with_replacement(folded,2))
        assert len(sums)==2*k*k+1 and sums[C+2*ell]==k
        assert sum(v>1 for v in sums.values())==1
        occ=Counter(s%ell for s in sums)
        conv=Counter()
        for r,c in freq.items():
            for t,h in freq.items():
                conv[(r+t)%ell]+=c*h
        T=n*(n+1)//2
        tv=sum(abs(Fraction(occ[r],len(sums))-Fraction(conv[r],n*n))
               for r in range(ell))/2
        assert tv<=Fraction(k-1,T)+Fraction(n-1,n*(n+1))
        totals['profile_family_checks']+=1


if __name__=='__main__':
    totals=Counter()
    for N in range(3,11):
        for mask in range(1,1<<N):
            a={i+1 for i in range(N) if mask>>i&1}
            if len(a)>=2:
                sample(a,N,totals)
    for q in (13,31,73,127):
        check_profiles(q,totals)
    print(json.dumps(dict(tests=dict(totals),examples=[parity_example(q)
                     for q in (5,7,13,19,43,73,127,251)]),indent=2))
