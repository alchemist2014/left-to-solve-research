"""Invert moving residual data and inspect the bad characteristic-three fiber."""
from collections import Counter
from math import comb
import json

from toric_field import Field


def verify(p, degree):
    f=Field(p,degree)
    q=f.order
    group=q-1
    interior=list(range(1,group))  # nonzero field elements except the multiplicative identity
    comp={x:f.comp(x) for x in interior}
    results=[]
    for weight in (2,3,4,5,6,7,8,9,10,12):
        # All geometric rows have nonzero H,K,c,1-c. Given u,r,c their
        # H,K are determined by division, which is subtraction of raw logs.
        counts=Counter()
        wild={}
        for u in interior:
            for r in interior:
                for tau in interior:
                    h=(tau-weight*u-3*r)%group
                    k=(comp[tau]-weight*comp[u]-3*comp[r])%group
                    counts[h,k,tau]+=1
                if p==3 and r==f.minus:
                    for h in range(group):
                        # C(-1)=0 iff (-1)Hu^A + (-1)K(1-u)^A=1.
                        other=f.comp((f.minus+h+weight*u)%group)
                        if other>=0:
                            k=(other-f.minus-weight*comp[u])%group
                            wild[h,k]=1+wild.get((h,k),0)
        cap=max(counts.values(),default=0)
        assert cap<=6*weight
        row=dict(weight=weight, branch_incidences=sum(counts.values()),max_per_fixed_value=cap)
        if p==3:
            val=weight
            while val%3==0: val//=3
            assert (val==1)==all(comb(weight,i)%3==0 for i in range(1,weight))
            if val>1: assert max(wild.values(),default=0)<=weight
            else: assert wild.get((f.minus,f.minus),0)==q-2
            # Identify rows of genuinely generic type (2,1,1) at 0,1,∞.
            # In characteristic three C has a unique root and can be inverted.
            index4=0; index3=0
            for h in range(group):
                for k in range(group):
                    for u in interior:
                        U=(h+weight*u)%group; V=(k+weight*comp[u])%group
                        if U==V or U==0 or V==0: continue
                        denominator=f.sub(U,V)
                        numerator=f.comp(V)
                        r=((numerator-denominator)*pow(3,-1,group))%group
                        assert f.add((U+3*r)%group,(V+3*f.comp(r))%group)==0
                        if (U+2*r)%group==0 and (V+2*f.comp(r))%group==0:
                            continue  # simultaneous numerator and denominator cancellation
                        # Fiber at r has quadratic coefficient 0 and cubic
                        # coefficient 4r-2, a unit unless r=-1.
                        cubic=f.sub(r,f.minus)
                        if cubic==-1: index4+=1
                        else:index3+=1
            row.update(wild_rational_index3=index3, wild_rational_index4=index4)
        results.append(row)
    return dict(q=q,data=results)


if __name__=='__main__':
    print(json.dumps([verify(p,e) for p,e in [(3,2),(3,3),(5,1),(7,1),(11,1),(13,1),(19,1)]],indent=2))
