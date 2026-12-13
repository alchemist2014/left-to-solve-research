"""Check the two-slope specialization and the final bounded survey."""
from collections import Counter
from json import load, dumps
from math import isqrt
from itertools import product

def factor(n):
    answer = {}
    for t in range(2,isqrt(n)+1):
        while n%t == 0:
            answer[t]=answer.get(t,0)+1
            n//=t
    if n>1:
        answer[n]=1
    return answer

def applicable(P,Q):
    fp,fq=factor(P),factor(Q)
    if len(fp)!=2 or fp.keys()!=fq.keys():
        return []
    a,b=fp
    hits=[]
    for p,q in [(a,b),(b,a)]:
        i,j,k,l=fp[p],fq[p],fp[q],fq[q]
        if i*l <= j*k:
            continue
        assert k%2==0
        u=min(q**k,min(p,q)*p**i)
        v=q**(k//2)*min(p,q)
        if max(u,v)**2>P:
            hits.append(dict(primes=[p,q],exponents=[i,j,k,l],base=P**2,
                             horizontal=u,vertical=v))
    return hits

def slopes():
    counts=Counter()
    # Synthetic limiting margins for U=(3,2), V=(2,3).
    for L in range(1,17):
        for A,B in product(range(2),repeat=2):
            for y in range(36):
                # independently translate x and y by multiples of their periods
                Y = y+6*(3*L+10)
                for j in range(2):
                    X=Y+(A-Y-3*j)%2
                    assert all(Y+2*i>=2*((X+3*i+L)//3) and
                               X+3*i>=2*((Y+2*i+L)//3) for i in [0,1])
                    assert sum(int((X+3*i)%2==A)*int((Y+2*i)%2==B)
                               for i in [0,1])==int(y%2==B)
                    counts['interior']+=1
            # Arbitrary initial rectangles include the whole digit window.
            # At a multiple of (6,4), all larger row coordinates are admissible.
            for x,y in product(range(16),repeat=2):
                step=0
                while x+6*step < 2*((y+3+4*step+L)//3):
                    step+=1
                for ell in [0,1,2,15,101]:
                    for j in range(4):
                        assert x+6*(step+ell)>=2*((y+j+4*(step+ell)+L)//3)
                        counts['translated_columns']+=1
                counts['initially_outside']+=int(step>0)
    return counts

orig=load(open('/vertical/results.json'))['survey']['remaining']
extra=[]
remain=[]
for P,Q in orig:
    found=applicable(P,Q)+applicable(Q,P)
    if found:
        extra.append(dict(pair=[P,Q],details=found))
    else:
        remain.append([P,Q])
assert [e['pair'] for e in extra]==[[72,108]]
assert extra[0]['details']==[dict(primes=[2,3],exponents=[3,2,2,3],base=5184,
                                  horizontal=9,vertical=6)]
assert len(remain)==10
print(dumps(dict(covered=extra,remaining=remain,count=len(remain),tests=slopes()),indent=2))
