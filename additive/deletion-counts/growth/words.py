"""Count the largest-dimensional two-row components at every exterior size."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import gcd
import json

letters = 'oaB'

def words(n, last=''):
    if n==0:
        yield ''
        return
    for m in letters:
        if m!=last:
            for tail in words(n-1,m):
                yield m+tail

def canonical(w):
    return min(v[i:]+v[:i] for v in (w,w[::-1]) for i in range(len(w)))

@cache
def cycles(n):
    return [w for w in words(n) if w[-1]!=w[0] and w==canonical(w)]

def walk(x,w,a,B):
    lab = dict(o=0,a=a,B=B)
    points = [x]
    for m in w:
        points.append(2*lab[m]-points[-1])
    return points

def ratio(p):
    u = walk(1,p,1,0)[-1]
    v = walk(0,p,0,1)[-1]-1
    assert u%2 and v%2
    g = gcd(u,v)
    return abs(v)//g, (-u if v>0 else u)//g

def gaps(points):
    return Counter(abs(x-y) for x,y in combinations(points,2))

@cache
def shapes(n,previous=()):
    # A long even cycle costs its length minus six. An odd one costs its length.
    if not n:
        return [()]
    out=[]
    for size in range(3,n+7):
        if size in (4,6):
            continue
        cost=size if size%2 else size-6
        if cost>n:
            continue
        for w in cycles(size):
            if previous and w<previous[0]:
                continue
            for tail in shapes(n-cost,(w,)):
                out.append((w,)+tail)
    return out

def examine(p,rings,a,B,r,parity):
    fixed=walk(a,p,a,B)
    assert fixed[-1]==B
    moving=[]
    for w in rings+('aoaoaB',)*r:
        x=walk(0,w,a,B)[-1]
        if len(w)%2:
            assert x%2==0
            v=walk(x//2,w,a,B)
            assert v[-1]==v[0]
            fixed.extend(v[:-1])
        elif x:
            return 'translation',None
        else:
            q=walk(0,w,a,B)[:-1]
            moving.extend((q[::2],q[1::2]))
    diff=gaps(fixed)
    for q in moving:
        diff.update(gaps(q))
    if diff[0]:
        return 'collision',None
    local={2*a,2*abs(B),2*abs(B-a)}
    assert len(local)==3
    if any(diff[d]>3+parity+len(moving) for d in local):
        return 'forced_gap',None
    # Reject a forced extra edge at one of the three sums.
    sums={0,2*a,2*B}
    fixed_edges=sum(x+y in sums for x,y in combinations(fixed,2))
    if fixed_edges!=len(fixed)-1 or 0 in fixed:
        return 'extra_edge',None
    for X,Y in zip(moving[::2],moving[1::2]):
        if sum(x+y in sums for x in X for y in Y)!=len(X)+len(Y):
            return 'extra_edge',None
    if moving:
        raise ArithmeticError(('nonhexagonal case needs review',p,rings,a,B,r))
    H=(a-B,B-a,a+B)
    assert set(gaps(H))==local
    assert [x+y for x,y in combinations(H,2)]==[0,2*a,2*B]
    L=max(fixed)-min(fixed)
    m=max(H)-min(H)
    assert min(H)-min(fixed)==max(fixed)-max(H)
    assert L%2==m%2==0
    mixed=Counter(x-y for x in H for y in fixed)
    mixed.update(y-x for x in H for y in fixed)
    peak=max(diff.values())
    contact=max(mixed.values())
    period=1 if all(x%2 for x in fixed) else 2
    assert contact<=5+parity and peak<=5+parity
    return 'retained',dict(a=a,B=B,path=p,rings=rings,fixed=sorted(fixed),
         H=sorted(H),L=L//2,m=m//2,period=period,seed_peak=peak,mixed_peak=contact)

def classify(parity):
    stats=Counter()
    accepted=[]
    for length in range(2,8+3*parity):
        bank=shapes(7+3*parity-length)
        for p in words(length):
            if p[0]=='a' or p[-1]=='B':
                continue
            a,B=ratio(p)
            if abs(B)<=a:
                continue
            for rings in bank:
                count=Counter(p+''.join(rings))
                q=sum(len(w)%2==0 for w in rings)
                target=2+parity+2*q
                r=target-count['a']
                if r<0 or count['o']!=target+1 or count['B']!=target+r:
                    continue
                state,rec=examine(p,rings,a,B,r,parity)
                stats[state]+=1
                if rec:
                    accepted.append(rec)
    assert len(accepted)=={-1:0,0:2,1:5}[parity]
    return dict(counts=stats,accepted=accepted)

def coefficient(rows,h):
    from math import factorial
    s=sum((1-Fraction(x['L']-x['m'],x['L'])**h)/(x['m']*x['period']) for x in rows)
    return 2*s/(2**(h-1)*factorial(h))

def main():
    out={"excluded_h_plus_one":classify(-1)}
    for i in (0,1):
        data=classify(i)
        data['leading']={2*h+i:str(coefficient(data['accepted'],h)) for h in range(2,7)}
        out[['even','odd'][i]]=data
    print(json.dumps(out,indent=2,sort_keys=True))

if __name__=='__main__':
    main()
