from itertools import combinations, product
from collections import Counter
import json
from math import comb

def positive_marks(base,positions,d):
    powers=[base**i for i in range(positions)]
    marks={0}
    for size in range(1,d+1):
        for exps in combinations(powers,size):
            for signs in product((1,-1),repeat=size-1):
                marks.add(exps[-1] + sum(a*b for a,b in zip(signs,exps[:-1])))
    return marks

def calc():
    table=[]
    for B,n in ((8,10),(9,11)):
        for d in range(2,5):
            marks=positive_marks(B,n,d)
            # Every tested target is a sum of distinct powers below n, hence <B^n/(B-1).
            # A missing top exponent >=n gives x>B^n(1-1/(B-1)) and thus cannot enter.
            for j in range(1,d):
                low=list(range((n+1)//2))
                high=list(range((n+1)//2,n))
                z=2*(d-j)
                targets=[sum(B**x for x in xs) for xs in combinations(high,z)]
                if not targets:continue
                m=[sum(t-a in marks for a in marks if 2*a<=t) for t in targets]
                assert min(m)>=comb(len(low),j)
                table.append(dict(B=B,n=n,d=d,j=j,target_count=len(targets),
                                  minimum=min(m),witness_floor=comb(len(low),j)))
    return table

print(json.dumps(calc(),indent=2))
