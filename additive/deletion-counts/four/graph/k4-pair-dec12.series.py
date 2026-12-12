"""Check equality of the exact two graph and cone counting series."""
import json,sys
from collections import Counter
graph=json.load(open(sys.argv[1]))
cone=json.load(open(sys.argv[2]))
# Terms (coefficient, exponent of numerator, tuple of factors 1-X^d).
terms=[]
def term(c,n,*factors):
    assert n >= 0 and all(d>0 for d in factors)
    terms.append((c,n,factors))
for line in graph['rigid']:
    d=line['span']
    term(2,d,d)
for family in graph['free']:
    f=family['base']
    assert f-family['rise']==9
    term(9,f,f,f)
    term(1,f,2*f)
    term(2,f+2,f,2)
    for t,m,d in family['exclusions']:
        term(-2,d,d)
for row in cone['lines']:
    d=row['A'][-1]
    term(-1,d,d)
for C in cone['cones']:
    I=C['index']
    a,b=C['A'][-1],C['B'][-1]
    for x,y in C['residues']:
        assert (a*x+b*y)%I==0
        term(-1,(a*x+b*y)//I,a,b)
    for Z in C['exclusions']:
        d=Z[-1]
        term(1,d,d)
# A common polynomial denominator does not need to be minimal.
powers=Counter()
for _,_,factors in terms:
    powers |= Counter(factors)
result=Counter()
for c,n,factors in terms:
    poly=[c]
    for d in (powers-Counter(factors)).elements():
        poly.extend([0]*d)
        for i in range(len(poly)-1,d-1,-1):
            poly[i]-=poly[i-d]
    for i,a in enumerate(poly):
        result[i+n]+=a
assert not any(result.values())
print('terms',len(terms),'denominator degree',sum(powers.elements()),'numerator slots',len(result),'nonzero',sum(bool(x) for x in result.values()))
