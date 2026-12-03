"""Exact split-model tests of the quadratic and quartic maps, in odd characteristic."""
from collections import Counter
from itertools import permutations, product
from math import gcd
from pathlib import Path
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from line_model import get_line, coprime_polynomials
from toric_field import Field


def run(family,p,e):
    q=p**e
    f=Field(p,e*(2 if family=='bose' else 3))
    v,marks,coordinate,points,coeffs=get_line(f,q,family)
    zero,one=-1,0
    two=f.add(one,one)
    three=f.add(two,one)
    def polyadd(a,b):
        return [f.add(a[i] if i<len(a) else zero,b[i] if i<len(b) else zero)
                for i in range(max(len(a),len(b)))]
    def polymul(a,b):
        out=[zero]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                out[i+j]=f.add(out[i+j],f.mul(x,y))
        return out
    def finite_critical_poly(U,V):
        # Characteristic polynomial of Ur³ on the cubic algebra C(r)=0.
        C=[f.sub(V,one),f.neg(f.mul(three,V)),f.mul(three,V),f.sub(U,V)]
        reduction=[(f.neg(c)-C[3])%f.period if c!=zero else zero for c in C[:3]]
        columns=[]
        vec=[f.mul(U,w) for w in reduction]
        for _ in range(3):
            columns.append(vec)
            vec=polyadd([zero,vec[0],vec[1]],[f.mul(vec[2],w) for w in reduction])
        determinant=[zero]
        for perm in permutations(range(3)):
            trm=[one]
            for i,j in enumerate(perm):
                trm=polymul(trm,[f.neg(columns[j][i]),one] if i==j else [f.neg(columns[j][i])])
            if sum(perm[i]>perm[j] for i in range(3) for j in range(i+1,3))%2:
                trm=[f.neg(w) for w in trm]
            determinant=polyadd(determinant,trm)
        assert determinant[3]==one
        return determinant
    stats=Counter()
    markset=set(marks)
    units=sum(gcd(i,v)==1 for i in range(v))
    all_deltas=range(0,v,gcd(4,v))
    deltas=all_deltas if q<=11 else sorted({all_deltas[i] for i in (0,1,len(all_deltas)//3,len(all_deltas)//2,len(all_deltas)-1)})
    for delta in deltas:
        stats['affine_parameter_pairs_covered']+=gcd(4,v)*units
        A,B=coeffs(delta,3)  # the three inputs have total coefficient five
        rows=[]
        for x in marks:
            U=f.mul(A,f.power(coordinate[x],2)); V=f.mul(B,f.power(f.comp(coordinate[x]),2))
            if U==V or min(U,V)<0 or one in (U,V):
                continue
            D=[V,f.sub(f.sub(U,V),f.mul(U,V)),f.mul(U,V)]
            if not coprime_polynomials(f,D,[D[1],f.mul(two,D[2])]):
                continue
            critical=finite_critical_poly(U,V)
            if critical[0]==zero or f.add(f.add(critical[0],critical[1]),f.add(critical[2],one))==zero:
                continue
            if p!=3:
                deriv=[critical[1],f.mul(two,critical[2]),three]
                if not coprime_polynomials(f,critical,deriv):
                    continue
                stats['tame_six_simple_branch_rows']+=1
            else:
                assert critical[1]==critical[2]==zero
                # unique root of C via inverse cube in characteristic three
                r=f.power((f.comp(V)-f.sub(U,V))%f.period,pow(3,-1,f.period))
                if r==f.neg(one):
                    continue
                assert f.mul(U,f.power(r,3))==f.power(f.neg(critical[0]),pow(3,-1,f.period))
                stats['wild_index_three_rows']+=1
            Nz,Nw=Counter(),Counter()
            for yy in points:
                if yy is None:
                    zval=f.neg(V)-f.sub(U,V)
                    zval%=f.period
                    tval=None
                else:
                    uy=f.mul(U,f.power(yy,2)); vy=f.mul(V,f.power(f.comp(yy),2))
                    den=f.sub(uy,vy)
                    num=f.comp(vy)
                    assert den!=zero or num!=zero
                    if den==zero:
                        zval=tval=None
                    else:
                        zval=(num-den)%f.period if num!=zero else zero
                        tval=f.mul(uy,zval)
                assert zval in points and tval in points
                Nz[zval]+=1; Nw[tval]+=1
            assert max(Nz.values())<=2 and max(Nw.values())<=4
            bz,bw=Counter(),Counter()
            for y,z in product(marks,repeat=2):
                w=(2*x+2*y+z-delta)%v
                if w in markset:
                    bz[coordinate[z]]+=1; bw[coordinate[w]]+=1
            for yy in coordinate.values():
                # Bose's missing rational boundary input is y=infinity; it sends
                # to finite z but necessarily has output infinity.
                z_extra=(family=='bose' and yy==(f.neg(V)-f.sub(U,V))%f.period)
                assert Nz[yy]==bz[yy]+int(z_extra)
                assert Nw[yy]==bw[yy]
                stats['physical_coefficients']+=2
            rows.append((D,critical,Nz,Nw))
        for i,(D,C,Z,W) in enumerate(rows):
            for D2,C2,Z2,W2 in rows[:i]:
                if coprime_polynomials(f,D,D2):
                    count=sum(Z[t]*Z2[t] for t in points)
                    assert (count-q-1)**2<=4*q
                    stats['quadratic_compact_hasse']+=1
                if C!=C2:
                    # Ordinary quartic product can have singularities above the
                    # three common fibers. For Bose all are nonrational except
                    # infinity; Singer's boundary is rat. over a cubic field.
                    count=sum(W[t]*W2[t] for t in points)
                    assert max(0,abs(count-q-1)-12)**2<=324*q
                    stats['quartic_bounded_genus_checks']+=1
        stats['distinct_reduced_translates']+=1
    return {'family':family,'q':q,**stats}


if __name__=='__main__':
    print(json.dumps([run(F,p,e) for F in ('bose','singer')
                      for p,e in [(3,1),(5,1),(7,1),(3,2),(11,1),(13,1),(17,1),(19,1)]],indent=2))
