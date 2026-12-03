"""Independent finite audit of modular counts, all ordinary offsets and deletion degrees."""
from collections import Counter
from itertools import combinations,product
import json
from math import gcd


def perfect(q):
    v=q*q+q+1
    for rest in combinations(range(2,v),q-1):
        D=(0,1)+rest
        if len({(x-y)%v for x in D for y in D if x!=y})==v-1:
            return D
    raise AssertionError('no perfect difference set')


def main():
    data=[]
    for q in (2,3,4,5):
        v=q*q+q+1
        D=perfect(q)
        checked=degrees=0
        for u in range(1,v):
            if gcd(u,v)!=1:continue
            for shift in range(v):
                A=sorted((u*x+shift-1)%v+1 for x in D)
                pairs=Counter(a+b for a,b in product(A,repeat=2))
                direct=Counter(a+b+c-d for a,b,c,d in product(A,repeat=4))
                # Ordinary pair-sums convolved with signed difference support.
                differences=Counter(x-y for x in A for y in A)
                separate=Counter()
                for h,r in pairs.items():
                    for d,m in differences.items():separate[h+d]+=r*m
                assert direct==separate
                cyclic=Counter()
                for h,r in pairs.items():cyclic[h%v]+=r
                for residue in range(v):
                    fiber=[h for h in range(3-v,3*v) if h%v==residue]
                    assert len(fiber)<=4
                    assert sum(direct[h] for h in fiber)==len(A)**2+q*cyclic[residue]
                    # Four-point character filter selects one quotient class
                    # precisely because the possible quotients span less than 4.
                    assert len({((h-residue)//v)%4 for h in fiber})==len(fiber)
                    checked+=len(fiber)
                for a in A:
                    incidence=sum(3 for y,z in product(A,repeat=2) if a+y+z in A)
                    incidence+=sum(1 for x,y,z in product(A,repeat=3) if x+y+z==a)
                    upper=3*sum(x<=v-a for x in A)+2*sum(x<=a for x in A)
                    assert incidence<=upper
                    degrees+=1
        data.append(dict(q=q,seed=list(D),ordinary_offset_tests=checked,degree_tests=degrees))
    print(json.dumps(data,indent=2))


if __name__=='__main__':
    main()
