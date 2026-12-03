"""Recover the hidden law on each actual rational parent, without choosing its eigenroots."""
from collections import Counter
from itertools import product
from math import gcd
from pathlib import Path
import json
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from line_model import get_line,coprime_polynomials
from toric_field import Field


def check(family,p,e):
    q=p**e
    field=Field(p,e*(2 if family=="bose" else 3))
    add,sub,mul,neg,comp=field.add,field.sub,field.mul,field.neg,field.comp
    period=field.period
    one,zero=0,-1
    two=add(one,one)
    four=add(two,two)
    v,marks,coord,points,coefficients=get_line(field,q,family)
    counts=Counter()
    mark_set=set(marks)
    def homogeneous(point):
        return (one,zero) if point is None else (point,one)
    for delta in range(0,v,gcd(2,v)):
        A,B=coefficients(delta,1)
        prodroot=-A%period
        sumroot=add(one,sub(prodroot,-B%period))
        delta_poly=[prodroot,neg(sumroot),one]
        is_double=mul(sumroot,sumroot)==mul(four,prodroot)
        def exceptional(x):
            return x is not None and add(mul(x,sub(x,sumroot)),prodroot)==zero
        usable=[x for x in points if not exceptional(x)]
        root_count=len(points)-len(usable)
        if is_double:
            assert root_count==1
            law="additive"
        else:
            assert root_count in (0,2)
            law="split" if root_count==2 else "nonsplit"
        counts[law+"_shifts"]+=1
        pos={x:i for i,x in enumerate(usable)}
        chart=[homogeneous(x) for x in usable]
        complete=[]
        for x,xden in chart:
            column=[]
            for y,yden in chart:
                mixed=mul(B,mul(sub(xden,x),sub(yden,y)))
                den=sub(mul(A,mul(x,y)),mixed)
                num=sub(mul(xden,yden),mixed)
                assert (den,num)!=(zero,zero)
                z=None if den==zero else (zero if num==zero else (num-den)%period)
                column.append(pos[z])
            complete.append(column)
        n=len(usable)
        # Write the ternary rule as x+y+z=constant in an abstract recovered group.
        # The zeroth usable point may be chosen as identity in these coordinates.
        table=[[complete[0][complete[i][j]] for j in range(n)] for i in range(n)]
        assert table[0]==list(range(n))
        for i,j,k in product(range(n),repeat=3):
            assert table[table[i][j]][k]==table[i][table[j][k]]
            assert (complete[i][j]==k)==(table[table[i][j]][k]==complete[0][0])
        counts["group_triples"]+=n**3
        orders=[]
        for a in range(n):
            t=a
            for o in range(1,n+1):
                if t==0:
                    orders.append(o)
                    break
                t=table[a][t]
            else:
                raise AssertionError("no finite order")
        assert max(orders)==(p if is_double else n)
        good=[m for m in marks if coord[m] in pos]
        for u,y,z in product(good,repeat=3):
            direct=(u+y+z-delta)%v in mark_set
            hidden=complete[pos[coord[u]]][pos[coord[y]]]==pos[coord[z]]
            assert direct==hidden
        counts["ordinary_parent_modular_triples"]+=len(good)**3
        bad=0
        for u in points:
            if u is None or u in (one,zero) or exceptional(u):
                continue
            U=mul(A,u)
            V=mul(B,comp(u))
            s=add(U,V)
            if U==one or V==one or s==zero or mul(U,V)==s:
                continue
            c=mul(U,sub(V,one))
            # Discriminant as polynomial at one unknown hidden root P;
            # sharing a root with delta_poly tests both geometric hidden punctures.
            branch=[mul(c,c),sub(mul(two,mul(c,s)),mul(four,mul(U,mul(V,V)))),mul(s,s)]
            if not coprime_polynomials(field,delta_poly,branch):
                bad+=1
            counts["rows_tested_against_both_geometric_roots"]+=1
        assert bad<=8
        counts["ramified_root_exceptions"]+=bad
        counts["shifts"]+=1
    return dict(family=family,q=q,**dict(sorted(counts.items())))


print(json.dumps([check(f,p,e) for f in ("bose","singer")
      for p,e in ((2,1),(3,1),(2,2),(5,1),(7,1),(2,3),(3,2),(11,1))],indent=2))
