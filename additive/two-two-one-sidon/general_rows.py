"""Check physical congruences, the Frobenius slot switch, and polynomial exceptions."""
import json
from collections import Counter
from itertools import product
from math import comb, gcd

from line_model import get_line
from toric_field import Field


def translation(marks, c, v):
    source = set(marks)
    image = {c*m % v for m in marks}
    shifts = [(c*marks[0]-t) % v for t in marks]
    return next(s for s in shifts if {(m+s) % v for m in source} == image)


def toric():
    stats = Counter()
    exceptional_parameters = []
    for family in ('bose','singer'):
        for p,e in [(2,1),(2,2),(2,3),(3,1),(3,2),(5,1),(7,1)]:
            q = p**e
            f = Field(p,e*(2 if family=='bose' else 3))
            v,marks,coord,_,constants = get_line(f,q,family)
            mset = set(marks)
            for A in (2,3,4,5,6,8,9,12):
                reduced = A
                while reduced%p == 0:
                    reduced //= p
                collapse_y = p == 2
                collapse_x = not collapse_y and reduced==1
                if collapse_y or collapse_x:
                    factor = 2 if collapse_y else A
                    shift = translation(marks,factor,v)
                    assert gcd(factor,v)==1
                actual_deltas=range(0,v,gcd(A+2,v))
                for delta in actual_deltas:
                    H,K=constants(delta,A+1)
                    if p==3 and reduced==1 and H==K==f.neg(0):
                        exceptional_parameters.append([family,q,A,delta])
                    for x,y,z in product(marks,repeat=3):
                        w=(A*x+2*y+z-delta)%v
                        point=f.mul(f.mul(f.mul(H,f.power(coord[x],A)),f.power(coord[y],2)),coord[z])
                        second=f.mul(f.mul(f.mul(K,f.power(f.comp(coord[x]),A)),f.power(f.comp(coord[y]),2)),f.comp(coord[z]))
                        satisfies = f.add(point,second)==0
                        # Bose has an additional compact boundary point; all coordinates
                        # here are units, so a torus solution is a physical mark.
                        assert satisfies==(w in mset)
                        if satisfies:
                            assert point==coord[w] and second==f.comp(coord[w])
                            stats['toric_modular_solutions']+=1
                        if collapse_x:
                            t=(A*x-shift)%v
                            assert t in mset and w==(t+2*y+z-(delta-shift))%v
                        if collapse_y:
                            t=(2*y-shift)%v
                            assert t in mset and w==(A*x+t+z-(delta-shift))%v
                        if collapse_x or collapse_y:
                            stats['frobenius_triples']+=1
                        stats['toric_physical_triples']+=1
    return dict(stats),exceptional_parameters


def ruzsa():
    stats=Counter()
    for p in (5,7,11,13):
        v=p*(p-1)
        g=next(j for j in range(2,p) if len({pow(j,i,p) for i in range(p-1)})==p-1)
        raw={i%p:i for i in range(v) if i%p==pow(g,i,p)}
        for A in (2,3,4,6,9):
            for shift in range(0,v,gcd(v,A+2)):
                H,D=pow(g,shift,p),shift%p
                for u,y in product(raw,repeat=2):
                    den=(H*pow(u,A,p)*y*y-1)%p
                    num=(A*u+2*y+D)%p
                    predicted=(set(raw) if not num else set()) if den==0 else {num*pow(den,-1,p)%p}-{0}
                    actual={z for z in raw if (A*raw[u]+2*raw[y]+raw[z]+shift)%v in raw.values()}
                    assert predicted==actual
                    stats['ruzsa_row_cells']+=1
                    stats['ruzsa_modular_solutions']+=len(actual)
    return dict(stats)


def polynomial():
    tested=0
    for p in (3,5,7,11,13,17):
        for A in range(2,101):
            a=A
            while a%p==0:
                a//=p
            interior=[i for i in range(1,A) if comb(A,i)%p]
            assert bool(interior)==(a>1)
            if a>1:
                assert interior[0]==A//a
            tested+=1
    return tested


if __name__=='__main__':
    metrics,actual=toric()
    print(json.dumps(dict(**metrics,**ruzsa(),binomial_tests=polynomial(),
                          char_three_exceptional_translates=actual),indent=2))
