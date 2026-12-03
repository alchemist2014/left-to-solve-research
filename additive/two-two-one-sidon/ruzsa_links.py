"""Exact fiber and normalization checks for 2x+2y+z=w on Ruzsa's graph."""
from collections import Counter
from itertools import product
from math import gcd, isqrt
import json


def share_root(f,g,p):
    """Common geometric root for univariate polynomials over the prime field."""
    f,g=list(f),list(g)
    while g:
        while len(f)>=len(g):
            start=len(f)-len(g)
            factor=f[-1]*pow(g[-1],-1,p)%p
            for j,a in enumerate(g):
                f[start+j]=(f[start+j]-factor*a)%p
            while f and not f[-1]:
                f.pop()
        f,g=g,f
    return len(f)>1


def row(p,U,B,eta):
    z=[0]*p
    w=[0]*p
    poles=0
    for y in range(p):
        den=(U*y*y-1)%p
        if not den:
            poles+=1
            continue
        v=(2*y+B)*pow(den,-1,p)%p
        s=(U*y*y*v)%p
        assert s==(2*y+B+v)%p
        z[v]+=1
        w[s]+=1
    # Include the rational infinity point on the source line.
    z[0]+=1
    infinity_z=poles
    infinity_w=poles+1
    assert infinity_z==1+eta[U]
    assert sum(z)+infinity_z==sum(w)+infinity_w==p+1
    assert z[0]==2 and w[0]==2
    assert all(z[t]==1+eta[(1+U*t*(t+B))%p] for t in range(p))
    assert all(w[t] == sum((2*U*y**3+U*(B-t)*y*y+t)%p==0 for y in range(p))
               for t in range(p))
    branch_z=(1,U*B%p,U)
    # U(t-B)^3-27t, listing just the three moving cubic branch values.
    branch_w=((-U*B**3)%p,(3*U*B*B-27)%p,-3*U*B%p,U)
    assert not share_root(branch_w,[(j*branch_w[j])%p for j in (1,2,3)],p)
    return (z+[infinity_z], w+[infinity_w], branch_z, branch_w)


def check(p):
    squares={i*i%p for i in range(1,p)}
    eta=[0]+[1 if i in squares else -1 for i in range(1,p)]
    total=Counter()
    for H,D in product(range(1,p),range(p)):
        total['parameter_pairs']+=1
        charts={}
        for u in range(1,p):
            U=H*u*u%p
            B=(2*u+D)%p
            if not B or U*B*B%p==4%p:
                continue
            charts[u]=(U,B,*row(p,U,B,eta))
            total['regular_rows']+=1
            total['finite_column_identities']+=2*p
        assert len(charts)>=p-1-5
        for u,(U,B,z,w,branch_z,branch_w) in charts.items():
            bz=bw=pole_partners=0
            for t,(U2,B2,z2,w2,branch_z2,branch_w2) in charts.items():
                pole_partners+=U==U2
                if share_root(branch_z,branch_z2,p):
                    bz+=1
                else:
                    points=sum(c*d for c,d in zip(z,z2))
                    assert abs(points-p-1)<=isqrt(4*p)
                    total['smooth_quadratic_hasse']+=1
                if share_root(branch_w,branch_w2,p):
                    bw+=1
                    continue
                # The common branch over output zero gives one ordinary double
                # point at (y,y')=(0,0). Replace it with its two tangent lines,
                # defined over the field exactly when UB/(U'B') is a square.
                raw=sum(c*d for c,d in zip(w,w2))
                points=raw+eta[U*B*U2*B2%p]
                # Arithmetic genus 4 minus this one geometric node gives 3.
                assert abs(points-p-1)<=isqrt(36*p)
                total['cubic_normalization_hasse']+=1
                total['rational_tangent_adjustment' if points>raw else 'conjugate_tangent_adjustment']+=1
            assert pole_partners<=2 and bz<=6 and bw<=15
    return dict(prime=p,**dict(sorted(total.items())))


def physical(p):
    v=p*(p-1)
    g=next(h for h in range(2,p) if len({pow(h,j,p) for j in range(p-1)})==p-1)
    source={i%p:i for i in range(v) if i%p==pow(g,i,p)}
    units=[a for a in range(1,v) if gcd(a,v)==1]
    units=units if p<=7 else sorted({1,units[len(units)//2],v-1})
    cuts=range(v) if p<=7 else sorted({0,1,v//3,v-1})
    counts=Counter()
    for a,b in product(units,cuts):
        counts['affine_lifts']+=1
        P={u:(a*i+b-1)%v+1 for u,i in source.items()}
        lookup={mark:u for u,mark in P.items()}
        shift=4*b*pow(a,-1,v)%v
        H,D=pow(g,shift,p),shift%p
        brute=set()
        for u,y,z in product(P,repeat=3):
            s=lookup.get((2*P[u]+2*P[y]+P[z]-1)%v+1)
            if s is not None:
                brute.add((u,y,z,s))
        direct_count=sum(2*P[u]+2*P[y]+P[z]==P[s] for u,y,z,s in brute)
        reconstructed=set()
        for u,y in product(P,repeat=2):
            X=H*u*u*y*y%p
            Y=(2*u+2*y+D)%p
            if X==1:
                candidates=P if Y==0 else ()
            else:
                candidates=(Y*pow(X-1,-1,p)%p,)
            for z in candidates:
                if z:
                    reconstructed.add((u,y,z,(X*z)%p))
        assert reconstructed==brute
        assert sum(2*P[u]+2*P[y]+P[z]<=v for u,y,z,s in reconstructed)==direct_count
        counts['source_triples']+=len(P)**3
        counts['modular_completions']+=len(brute)
        counts['ordinary_completions']+=direct_count
    return dict(prime=p,**dict(sorted(counts.items())))


if __name__=='__main__':
    print(json.dumps(dict(field=[check(p) for p in (5,7,11,13,17,19)],
                          physical=[physical(p) for p in (5,7,11,13,17,19)]),indent=2))
