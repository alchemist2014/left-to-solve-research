"""Classify the k=4, L=2 one-deletion failures via edge words.
Adapted from the k=3 path generator. Only the Python standard library is required.
Invoke without -O.
"""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
from fractions import Fraction
from math import gcd
import json

alphabet = 'oaB'
total = (5, 4, 4)

def substocks(stock):
    for x in range(stock[0]+1):
        for y in range(stock[1]+1):
            for z in range(stock[2]+1):
                yield x, y, z

def subtract(stock, part):
    return tuple(i-j for i,j in zip(stock,part))

def words(stock, last=''):
    if not any(stock):
        yield ''
    for j, letter in enumerate(alphabet):
        if stock[j] and letter != last:
            residual = list(stock)
            residual[j] -= 1
            for tail in words(residual, letter):
                yield letter + tail

def canonical(w):
    return min(u[i:]+u[:i] for u in (w,w[::-1]) for i in range(len(w)))

@cache
def cycles(stock, lower=''):
    if not any(stock):
        return ((),)
    choices = []
    for part in substocks(stock):
        if sum(part)<3:
            continue
        for w in words(part):
            if w[0]==w[-1] or w<lower or w!=canonical(w):
                continue
            for rest in cycles(subtract(stock,part), w):
                choices.append((w,)+rest)
    return tuple(choices)

def walk(x, w, a, B):
    labels = {'o':0, 'a':a, 'B':B}
    marks = [x]
    for letter in w:
        marks.append(2*labels[letter]-marks[-1])
    return marks

def scales(path):
    # Endpoint discrepancy for coefficients (1,0) and (0,1).
    u = walk(1,path,1,0)[-1]
    v = walk(0,path,0,1)[-1]-1
    assert u%2 and v%2
    g = gcd(u,v)
    return abs(v)//g, (-u if v>0 else u)//g

def differences(marks):
    return Counter(abs(x-y) for x,y in combinations(marks,2))

def inspect(path,rings,a,B,rigid,free):
    pts=walk(a,path,a,B)
    assert pts[-1]==B
    moving=[]
    for w in rings:
        shift=walk(0,w,a,B)[-1]
        if len(w)%2:
            pts+=walk(shift//2,w,a,B)[:-1]
        elif shift:return 'even_translation'
        else:moving.append(w)
    # Within either parity class of a free cycle, changing the initial mark
    # translates all entries by the same amount. Internal gaps therefore persist.
    counts=differences(pts)
    for w in moving:
        v=walk(0,w,a,B)[:-1]
        counts.update(differences(v[::2]))
        counts.update(differences(v[1::2]))
    if 0 in counts:return 'duplicate'
    if max(counts.values())>5:return 'diff'
    if moving:
        assert moving==['BaoBao']
        assert rings==("BaoBao",) and len(pts)==8
        assert gcd(*pts)==1 and all(x%2 for x in pts)
        H=tuple(sorted((a-B,B-a,a+B)))
        P=sorted(v[::2])
        Q=sorted(v[1::2])
        assert tuple(x-(B-a) for x in Q)==H==tuple(x+(B-a) for x in P)
        assert (min(pts)+max(pts))==(min(H)+max(H))
        free.append(dict(path=path,a=a,B=B,H=H,points=pts,rings=rings))
        return 'free'
    assert len(pts)==14
    d=gcd(*(x-min(pts) for x in pts))
    assert -2*min(pts)%d==0
    X=tuple(sorted((x-min(pts))//d for x in pts))
    s=-2*min(pts)//d
    assert valid(X,s)
    rigid.append(dict(path=path,a=a,B=B,A=X,s=s,rings=rings,span=X[-1]))
    return 'fixed'

def valid(A,s):
    assert len(A)==14
    if len(set(A))!=14 or max(differences(A).values())>5:return False
    sums=Counter(x+y for x,y in combinations_with_replacement(A,2))
    bad={t for t,v in sums.items() if v>4}
    if len(bad)!=3 or s not in bad or any(sums[t]!=5 for t in bad):return False
    if sum(s-x not in A for x in A)!=4:return False
    return not any(all(t-x in A for t in bad) for x in A)

def realization(row,t,m):
    H=row['H']
    points=sorted([x*t for x in row['points']]+[x*t+y for x in H for y in (m,-m)])
    assert t>0 and m>0 and t%2==m%2
    assert all(x%2==t%2 for x in points)
    A=tuple((x-points[0])//2 for x in points)
    assert A[-1]==max(t*row['base'],t*row['rise']+m)
    return A,-points[0]

def generic(row):
    pts=row['points']
    H=row['H']
    row['base']=(max(pts)-min(pts))//2
    row['rise']=(max(H)-min(H))//2
    forms=[(x,0) for x in pts]+[(x,y) for x in H for y in (1,-1)]
    # Compare every mark and unordered sum, including diagonal sums.
    # Differences coincide only when two such sums coincide.
    all_forms=set(forms)|{(x+z,y+w) for (x,y),(z,w) in combinations_with_replacement(forms,2)}
    slopes={Fraction(v-y,x-u) for (v,u),(y,x) in combinations(all_forms,2) if (v-y)*(x-u)>0}
    assert valid(*realization(row,2,2*(1+int(max(slopes)))))
    excluded=[]
    for slope in sorted(slopes):
        t,m=slope.denominator,slope.numerator
        if (m-t)%2:t,m=2*t,2*m
        A,s=realization(row,t,m)
        if not valid(A,s):
            excluded.append((t,m,A[-1]))
    row['exclusions']=excluded
    row['critical_slopes']=len(slopes)
    row['excluded_rays']=len(excluded)
    return Fraction(1,row['base'])-Fraction(row['rise'],2*row['base']**2)

def compare(rigid,free,N):
    seen=set()
    def add(A,s):
        assert valid(A,s)
        for X,z in ((A,s),(tuple(A[-1]-x for x in reversed(A)),2*A[-1]-s)):
            assert X[-1]<=N and (X,z) not in seen
            seen.add((X,z))
    for row in rigid:
        for t in range(1,N//row['span']+1):
            add(tuple(t*x for x in row['A']),t*row['s'])
    hist={}
    for row in free:
        before=len(seen)
        for t in range(1,N//row['base']+1):
            for m in range(2-t%2,N-t*row['rise']+1,2):
                A,s=realization(row,t,m)
                if valid(A,s):add(A,s)
        hist[row['path']]=len(seen)-before
    counts=Counter(A[-1] for A,s in seen)
    def formula(n):
        k=sum(n//row['span'] for row in rigid)
        for row in free:
            k+=sum((n-t*row['rise']+t%2)//2 for t in range(1,n//row['base']+1))
            k-=sum(n//span for t,m,span in row['exclusions'])
        return 2*k
    for n in range(1,N+1):
        assert formula(n)==sum(c for d,c in counts.items() if d<=n)
    return dict(formula={n:formula(n) for n in [50,100,150,1000,10000,100000]},
                families=hist,through=N,total=len(seen),by_span=dict(sorted(counts.items())))

def main():
    counts=Counter()
    rigid=[]
    free=[]
    for stock in substocks(total):
        if not sum(stock):continue
        for path in words(stock):
            if path[0]=='a' or path[-1]=='B':continue
            a,B=scales(path)
            for rings in cycles(subtract(total,stock)):
                if abs(B)<=a:
                    counts['norm']+=1
                    continue
                counts[inspect(path,rings,a,B,rigid,free)]+=1
    area=sum(generic(row) for row in free)
    results=compare(rigid,free,150)
    assert len(rigid)==8 and len(free)==2
    assert area==Fraction(3293,29400)
    assert [results['formula'][n] for n in (50,100,150)]==[64,646,1786]
    print(json.dumps(dict(statistics=counts,rigid=rigid,free=free,coefficient=str(area),counts=results),indent=2))

if __name__=="__main__":
    if not __debug__:
        raise ValueError("Run without -O")
    main()
