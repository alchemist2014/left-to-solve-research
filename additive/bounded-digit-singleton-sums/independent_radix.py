"""Compare every literal representation with a finite local model in six bases."""
from fractions import Fraction
from itertools import product
import json


def digit_sum(x,b):
    total=0
    while x:
        x,r=divmod(x,b)
        total+=r
    return total


def sparse_values(lim,b,d):
    vals=[(0,0)]
    unit=1
    while unit<=lim:
        ext=[]
        for x,w in vals:
            for j in range(1,1+min(b-1,d-w,(lim-x)//unit)):
                ext.append((x+j*unit,w+j))
        vals.extend(ext)
        unit*=b
    return vals


def single_region(total,b,d):
    return [(x,w,digit_sum(total-x,b)) for x,w in sparse_values(total,b,d)
            if digit_sum(total-x,b)<=d]


def verify(b):
    d=3
    margin=2*d+1
    centers=(11,25,41,58)
    tiny=Fraction(1,b)
    templates=[(tiny,1), (1,1), (b-1,tiny), (1,tiny,1),
               (b+1,1,tiny), (tiny,1,tiny,1), (tiny,b-1,1,tiny)]
    highest=max(int(sum(v*b**t for v,t in zip(template, centers))) for template in templates)+10
    universe=[x for x,_ in sparse_values(highest,b,d)]
    supported=set(universe)
    total_cases=literal_pairs=mixed=empty=0
    for template,offset in product(templates,(0,1,3,7)):
        value=int(offset+sum(v*b**t for v,t in zip(template,centers)))
        actual={(x,value-x) for x in universe if 2*x<=value and value-x in supported}
        local=[[(x,w,wy) for x,w,wy in single_region(offset,b,d)]]
        for coefficient,anchor in zip(template,centers):
            symbol=int(coefficient*b**margin)
            local.append([(x*b**(anchor-margin),w,wy) for x,w,wy in single_region(symbol,b,d)])
        predictions=set()
        for placement in product(*local):
            if sum(w for _,w,_ in placement)>d or sum(v for _,_,v in placement)>d:
                continue
            x=sum(n for n,_,_ in placement)
            predictions.add(tuple(sorted((x,value-x))))
        assert actual==predictions
        total_cases+=1
        literal_pairs+=len(actual)
        empty+=not actual
        mixed+=len(actual)>1
    return dict(base=b,per_mark_digit_sum=d,targets=total_cases,
                literal_operands=len(universe),literal_pairs=literal_pairs,
                empty_targets=empty,multiply_represented_targets=mixed)


if __name__=='__main__':
    print(json.dumps([verify(b) for b in (2,3,4,5,7,10)],indent=2))
