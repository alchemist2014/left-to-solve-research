"""Exact counts on every unit image and cyclic shift of projective Singer examples."""
from collections import Counter,defaultdict
from itertools import combinations,product
from math import gcd,comb
import json


class Field:
    def __init__(self,q):
        self.q=q
        binary={4:7,8:11,16:19,32:37}
        odd_extensions={9:(3,(2,0)),25:(5,(2,0)),27:(3,(1,1,0))}
        def coeff(a,p,r):
            result=[]
            for _ in range(r):
                result.append(a%p)
                a//=p
            return result
        def encode(a,p):
            return sum(c*p**i for i,c in enumerate(a))
        def add(a,b):
            if q in binary: return a^b
            if q in odd_extensions:
                p,f=odd_extensions[q];r=len(f)
                return encode([(x+y)%p for x,y in zip(coeff(a,p,r),coeff(b,p,r))],p)
            return (a+b)%q
        def mul(a,b):
            if q in binary:
                z=0
                while b:
                    if b&1: z^=a
                    a<<=1
                    if a&q: a^=binary[q]
                    b>>=1
                return z
            if q in odd_extensions:
                p,f=odd_extensions[q];r=len(f)
                v=[0]*(2*r-1)
                for i,x in enumerate(coeff(a,p,r)):
                    for j,y in enumerate(coeff(b,p,r)): v[i+j]+=x*y
                for idx in range(2*r-2,r-1,-1):
                    for j,c in enumerate(f): v[idx-r+j]+=v[idx]*c
                return encode([x%p for x in v[:r]],p)
            return (a*b)%q
        self.add=[[add(a,b) for b in range(q)] for a in range(q)]
        self.mul=[[mul(a,b) for b in range(q)] for a in range(q)]
        assert all(set(row)==set(range(q)) for row in self.mul[1:])

    def singer(self):
        q=self.q;v=q*q+q+1
        add,mul=self.add,self.mul
        # Projective powers of X in X^3=A+B*X+C*X^2; the output is the
        # projective line with last coordinate zero, a translate of trace zero.
        for A,B,C in product(range(1,q),range(q),range(q)):
            if any(mul[mul[x][x]][x]==add[A][add[mul[B][x]][mul[C][mul[x][x]]]] for x in range(q)):
                continue
            x,y,z=1,0,0
            marks=[]
            for i in range(v):
                if z==0: marks.append(i)
                x,y,z=mul[A][z],add[x][mul[B][z]],add[y][mul[C][z]]
                if y==z==0: break
            if i+1==v:
                assert len(marks)==q+1
                assert len({(a-b)%v for a in marks for b in marks if a!=b})==v-1
                return marks
        raise AssertionError('missing primitive projective generator')


def normalized_orbit(marks,v):
    return min(tuple(sorted((x-a)%v for x in marks)) for a in marks)


def main():
    data=[]
    for q in (2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32):
        v=q*q+q+1
        D=Field(q).singer()
        types=Counter()
        for u in range(1,v):
            if gcd(u,v)==1:
                types[normalized_orbit([u*d%v for d in D],v)]+=1
        hist=Counter()
        for base,mult in types.items():
            # Each distinct dilation covered by a weight here has the same
            # multiset of ordinary counts after sweeping all v cyclic shifts.
            for s in range(v):
                X=sorted((a+s-1)%v+1 for a in base)
                pos={b-a for a,b in combinations(X,2)}
                count=sum(1 for a in X for b in X if a+b in pos)
                if q<=5:
                    brute=sum(a+b+c in X for a,b,c in product(X,repeat=3))
                    assert brute==count
                hist[count]+=mult
        assert sum(hist.values())==v*sum(gcd(u,v)==1 for u in range(v))
        data.append(dict(q=q,v=v,unit_shift_pairs=sum(hist.values()),translation_classes=len(types),
                         minimum=min(hist),maximum=max(hist),zero=hist[0],
                         total_ordered_solutions=sum(c*m for c,m in hist.items())))
    print(json.dumps(data,indent=2))

if __name__=='__main__':
    main()
