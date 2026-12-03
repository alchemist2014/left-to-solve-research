from itertools import combinations_with_replacement, product
from fractions import Fraction
from collections import Counter
import json


def samples(base, indices):
    """All nonnegative integer marks from 0,1,2 signed atoms plus offsets −1,0,1."""
    atoms=[sgn*base**i for i in indices for sgn in (-1,1)]
    sums={0,*atoms}
    sums.update(x+y for x,y in combinations_with_replacement(atoms,2))
    return {n+r for n in sums for r in (-1,0,1) if n+r>=0}


def pairs(marks,target):
    return {(x,target-x) for x in marks if 2*x<=target and target-x in marks}


def transfer(base):
    cases=counts=0
    for centers in [(9,22,36),(9,22,36,50)]:
        full=samples(base,range(centers[-1]+4))
        visible={0,1,2}
        for p in centers:
            visible.update(range(p-3,p+4))
        local=samples(base,sorted(visible))
        for signs in product((-1,1),repeat=len(centers)-1):
            head=sum(s*base**t for s,t in zip(signs+(1,),centers))
            for low in range(-2,3):
                target=head+low
                actual=pairs(full,target)
                assert actual==pairs(local,target)
                cases+=1
                counts+=len(actual)
    return dict(base=base,targets=cases,literal_pairs=counts)


def cancellation(records=10):
    marks=[]
    targets=[]
    for i in range(2,2+records):
        p=i**3
        x,y,z=(8**(p+j*i) for j in range(3))
        marks.extend([y-x,z-y])
        targets.append(z-x)
    reps=Counter(x+y for x,y in combinations_with_replacement(marks,2))
    assert max(reps.values())==1 and all(reps[t]==1 for t in targets)
    return dict(records=records,marks=len(marks),sidon_pairs=len(reps),
                hidden_middle_targets=len(targets))


def value(w,b):
    n=0
    for j in w:
        n=b*n+j
    return n


def languages():
    count=neg=0
    for b in (2,3,4,7):
        words=[(),(0,),(1,),(b-1,),(1,0)]
        for w0,w1,w2 in product(words,repeat=3):
            for u,v in product(words[1:],repeat=2):
                p=Fraction(value(u,b),b**len(u)-1)
                q=Fraction(value(v,b),b**len(v)-1)
                a=(value(w0,b)+p)*b**(len(w1)+len(w2))
                t=(value(w1,b)+q-p*b**len(w1))*b**len(w2)
                c=value(w2,b)-q*b**len(w2)
                for k,l in product(range(4),repeat=2):
                    got=a*b**(k*len(u)+l*len(v))+t*b**(l*len(v))+c
                    assert got==value(w0+u*k+w1+v*l+w2,b)
                    count+=1
                    neg+=t<0
    return dict(repeated_word_evaluations=count,negative_middle_coefficient=neg)


if __name__=='__main__':
    print(json.dumps(dict(radix=[transfer(b) for b in (2,3,5,8)],
                          counterexample=cancellation(), regular=languages()),indent=2))
