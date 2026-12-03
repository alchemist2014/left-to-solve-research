"""Exact small-field tests for hidden Ruzsa groups and regular output fibers."""
from collections import Counter
from itertools import product
import json


class Field:
    def __init__(self,p):
        self.p = p
        self.nonresidue = next(x for x in range(2,p) if pow(x,(p-1)//2,p) == p-1)
    def add(self,x,y):
        p=self.p
        return (x%p+y%p)%p + p*((x//p+y//p)%p)
    def neg(self,x):
        p=self.p
        return (-x)%p+p*((-(x//p))%p)
    def mul(self,x,y):
        p=self.p
        a,b,c,d=x%p,x//p,y%p,y//p
        return (a*c+b*d*self.nonresidue)%p+p*((a*d+b*c)%p)
    def power(self,x,e):
        if not x and e<0: raise ZeroDivisionError
        e=e%(self.p**2-1) if e<0 else e
        out=1
        while e:
            if e%2: out=self.mul(out,x)
            x=self.mul(x,x)
            e//=2
        return out
    def div(self,x,y):
        return self.mul(x,self.power(y,-1))
    def sub(self,x,y):
        return self.add(x,self.neg(y))
    def cyclic_logs(self,group):
        for g in group:
            x=1
            logs={}
            while x not in logs:
                logs[x]=len(logs)
                x=self.mul(x,g)
            if len(logs)==len(group):
                return logs
        raise AssertionError('not cyclic')


def check(p):
    f=Field(p)
    split_logs=f.cyclic_logs(range(1,p))
    nonsplit_logs=f.cyclic_logs([u for u in range(1,p*p) if f.power(u,p+1)==1])
    sqrt={}
    for z in range(p*p):
        sqrt[f.mul(z,z)]=z
    totals=Counter()
    for H,D in product(range(1,p),range(p)):
        delta=(D**2-4*pow(H,-1,p))%p
        rad=sqrt[delta]
        alpha=f.div(f.add((-D)%p,rad),2)
        beta=f.div(f.sub((-D)%p,rad),2)
        assert f.mul(alpha,beta)==pow(H,-1,p) and f.add(alpha,beta)==(-D)%p
        if delta==0:
            mode='additive'
            alpha,beta=alpha%p,beta%p
            ids={u:pow(u-alpha,-1,p) for u in range(1,p) if u!=alpha}
            constant=-pow(alpha,-1,p)%p
            order=p
        else:
            mode='split' if alpha<p else 'nonsplit'
            logs=split_logs if mode=='split' else nonsplit_logs
            ids={u:logs[f.div(f.sub(u,alpha),f.sub(u,beta))]
                 for u in range(1,p) if u not in (alpha,beta)}
            constant=logs[f.div(alpha,beta)]
            order=len(logs)
        totals[mode+'_laws']+=1
        assert len(set(ids.values()))==len(ids) and order-len(ids)<=4
        for u,y,z in product(ids,repeat=3):
            raw=(H*u*y*z-u-y-z-D)%p==0
            linear=(ids[u]+ids[y]+ids[z]-constant)%order==0
            assert raw==linear
            totals['triple_equivalences']+=1
            if raw:
                totals['regular_triples']+=1
                s=(H*u*y*z)%p
                if order%3==0 and s in ids:
                    totals['quotient_four_positions']+=1
        if mode=='additive':
            continue
        for u in ids:
            pole=pow(H*u,-1,p)
            zero=(-u-D)%p
            if pole==zero: continue
            if any(f.power(f.sub((u+D)%p,b),2)
                   ==f.div(f.mul(4%p,b),(H*u)%p) for b in (alpha,beta)):
                continue
            for b in (alpha,beta):
                # Monic numerator of output(y)-b. Check no other tame puncture.
                for y in (0,pole,zero,alpha,beta):
                    val=f.add(f.add(f.mul(y,y),f.mul(f.sub((u+D)%p,b),y)),
                              f.div(b,(H*u)%p))
                    assert val
                    totals['noncoinciding_tame_punctures']+=1
            totals['regular_double_output_fibers']+=1
    return dict(prime=p,**dict(sorted(totals.items())))


if __name__=='__main__':
    print(json.dumps([check(p) for p in (5,7,11,13,17,19)],indent=2))
