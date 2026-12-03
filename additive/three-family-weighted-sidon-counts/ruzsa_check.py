"""All-offset Ruzsa quadruples, checked by independent ordered enumeration."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb, gcd
import json


def generator(p):
    return next(g for g in range(2,p) if len({pow(g,i,p) for i in range(p-1)})==p-1)


def direct_interval_formula(v,t):
    # Four positive coordinates in [1,v] summing to t+v+1 after reflecting w.
    return sum((-1)**j*comb(4,j)*comb(t+v-j*v,3) for j in range(5) if t+v-j*v>=3)


def prime_checks(p):
    g=generator(p)
    v=p*(p-1)
    points=[u for u in range(v) if pow(g,u,p)==u%p]
    assert len(points)==p-1
    units=[a for a in range(1,v) if gcd(a,v)==1]
    cuts=range(v)
    if p>=11:
        units=sorted({1,units[len(units)//3],v-1})
        cuts=sorted({0,1,v//3,v-1})
    lifts=offset_tests=quadruples=endpoint_tests=0
    zero_counts=[]; intersections=[]
    max_residual=0
    for a,b in product(units,cuts):
        marks=sorted((a*u+b-1)%v+1 for u in points)
        sums=Counter(s+t for s,t in combinations_with_replacement(marks,2))
        assert max(sums.values())==1
        differences={w-z for w,z in product(marks,repeat=2) if w>z}
        assert len(differences)==len(marks)*(len(marks)-1)//2
        # Route 1: assign all four variables directly, no splitting formula.
        counts=Counter(x+y+z-w for x,y,z,w in product(marks,repeat=4))
        quadruples+=sum(counts.values())
        ordered_pair_sums=Counter(x+y for x,y in product(marks,repeat=2))
        by_carries=Counter()
        # Route 2: recover directed lower endpoints from the CRT formulas, apply both cuts.
        inverse=pow(a,-1,v)
        inv_points={t%p:t for t in points}
        signed_diff=Counter({0:len(marks)})
        for res in range(v):
            exp=inverse*res%v
            X,Y=pow(g,exp,p),exp%p
            if X==1 or Y==0:
                continue
            w=Y*pow(X-1,-1,p)%p
            e=(a*inv_points[w]+b-1)%v+1
            physical=res if e+res<=v else res-v
            assert physical!=0
            signed_diff[physical]+=1
            endpoint_tests+=1
        assert set(differences)=={d for d in signed_diff if d>0}
        # Solve each quadratic from scratch for the cyclic sum and lift all ordered roots.
        rooted_sums=Counter()
        for res in range(1,v+1):
            exp=inverse*(res-2*b)%v
            X,Y=pow(g,exp,p),exp%p
            for z in range(1,p):
                if (z*z-Y*z+X)%p==0:
                    e=(a*inv_points[z]+b-1)%v+1
                    rooted_sums[res if e<res else res+v]+=1
                    endpoint_tests+=1
        assert rooted_sums==ordered_pair_sums
        for n,norder in rooted_sums.items():
            for d,ndiff in signed_diff.items():
                by_carries[n-d]+=norder*ndiff
        assert by_carries==counts
        intersection=len(differences.intersection(sums))
        diag=sum(2*x in differences for x in marks)
        assert counts[0]==2*intersection-diag
        for t in range(2-v,3*v+1):
            exact_model=direct_interval_formula(v,t)
            if p<=7:
                assert exact_model==sum((v-abs(n-t))*min(n-1,2*v+1-n)
                                        for n in range(max(2,t-v+1),min(2*v,t+v-1)+1))
            residual=abs(p**4*counts[t]-exact_model)
            max_residual=max(max_residual,residual)
            offset_tests+=1
        zero_counts.append(counts[0]); intersections.append(intersection)
        lifts+=1
    return {'prime':p,'v':v,'affine_lifts':lifts,'four_variable_assignments':quadruples,
            'complete_offset_tests':offset_tests,'field_endpoint_checks':endpoint_tests,
            'zero_count_range':[min(zero_counts),max(zero_counts)],
            'intersection_range':[min(intersections),max(intersections)],
            'max_abs_offset_discrepancy_as_fraction_of_v':str(Fraction(max_residual,p**4*v))}


if __name__=='__main__':
    print(json.dumps([prime_checks(p) for p in (3,5,7,11,13,17,19)],indent=2))
