"""Rank cones, their lattice indices, and exact exceptional rays at k=4."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import gcd, lcm
import json

def kernel(n, equations):
    """Return an integral basis over Q of the homogeneous solution space."""
    pivots = []
    free = set(range(n))
    for row in equations:
        v = list(map(Fraction, row))
        for j, u in pivots:
            if v[j]:
                v = [x - v[j] * y for x, y in zip(v, u)]
        if any(v):
            j = next(i for i in range(n) if v[i])
            free.remove(j)
            pivots.append((j, [x / v[j] for x in v]))
    basis = []
    for k in sorted(free):
        v = [0] * n
        v[k] = 1
        for j, u in reversed(pivots):
            v[j] = -sum(a*x for a,x in zip(u, v))
        den = lcm(*(x.denominator for x in v))
        sol = tuple(int(x*den) for x in v)
        assert all(sum(a*x for a,x in zip(row,sol)) == 0 for row in equations)
        basis.append(sol)
    return basis

def relations(mates):
    diagonal = [i for i,j in mates.items() if i==j]
    rows = []
    for i,j in mates.items():
        if i>=j:
            continue
        v = [0]*14
        v[i] = v[j] = 1
        if diagonal:
            v[diagonal[0]] -= 2
        rows.append(v)
    return rows

def valid(A,s,O):
    assert A[0]==0 and all(x<y for x,y in zip(A,A[1:]))
    if tuple(i for i,x in enumerate(A) if s-x not in A)!=O:
        return False
    d=Counter(y-x for x,y in combinations(A,2))
    if max(d.values())>5:
        return False
    r=Counter(x+y for x,y in combinations_with_replacement(A,2))
    if r[s]!=5:
        return False
    bad=[i for i in r if r[i]>4]
    return len(bad)==3 and not any(all(i-x in A for i in bad) for x in A)

def primitive(x):
    u=min(x)
    g=gcd(*(a-u for a in x))
    return tuple((a-u)//g for a in x)

def gap_vectors(M):
    return Counter(tuple(y-x for x,y in zip(a,b)) for a,b in combinations(M,2))

def rays_of(M):
    rays=set()
    for (a,b),(c,d) in zip(M,M[1:]):
        # Make this adjacent gap zero. Try both signs.
        for i,j in ((d-b,a-c),(b-d,c-a)):
            X=[x*i+y*j for x,y in M]
            if all(x<=y for x,y in zip(X,X[1:])):
                rays.add(primitive(X))
    assert len(rays)<=2
    return sorted(rays)

def chamber(A,B,F,O):
    # All positive integral combinations lie in the strict order cone.
    def mix(x,y):
        return tuple(x*a+y*b for a,b in zip(A,B))
    def center(X):
        return X[F[0]]+X[F[-1]]
    points=list(zip(A,B))
    I=gcd(*(x*v-y*u for (x,y),(u,v) in combinations(points,2)))
    assert I>0
    residues=[(x,y) for x,y in product(range(1,I+1),repeat=2)
              if all(v%I==0 for v in mix(x,y))]
    assert len(residues)==I
    # Every non-identical pair-sum equality is a pair of positive differences
    # becoming equal. Such equality can occur on at most one internal ray.
    delta=gap_vectors(points)
    slopes=set()
    for (x,y),(u,v) in combinations(delta,2):
        if (x-u)*(y-v)<0:
            slopes.add(Fraction(v-y,x-u))
    generic=mix(1+max([int(r) for r in slopes]+[0]),1)
    assert valid(generic,center(generic),O)
    exclude=[]
    for r in sorted(slopes):
        X=primitive(mix(r.numerator,r.denominator))
        if not valid(X,center(X),O):
            exclude.append(X)
    return dict(A=A,B=B,outer=O,index=I,residues=residues,
                exclusions=exclude,extra_equalities=len(slopes))

def inspect():
    stats=Counter()
    lines=[]
    cones=[]
    dim=Counter()
    for O in combinations(range(14),4):
        F=tuple(i for i in range(14) if i not in O)
        def pair(X):
            return dict(zip(X,reversed(X)))
        c=pair(F)
        for rest in combinations(F[1:],4):
            U=(F[0],)+rest
            V=tuple(i for i in F if i not in U)
            p,q=pair(sorted(U+O)),pair(sorted(V+O))
            if any(not (all(a[i]<b[i] for i in T) or all(a[i]>b[i] for i in T))
                   for a,b,T in ((p,c,U),(q,c,V),(p,q,O))):
                stats['partner_order']+=1
                continue
            Y=kernel(14,relations(c)+relations(p)+relations(q))
            dim[len(Y)]+=1
            if not Y:
                stats['zero']+=1
                continue
            M=tuple(zip(*Y))
            if len(set(M))!=14 or any(tuple(-v for v in M[j]) in M for j in O):
                stats['forced_coincidence_or_mate']+=1
                continue
            if len(Y)==1:
                a=Y[0]
                if a[0]>a[-1]:
                    a=tuple(-x for x in a)
                if sorted(a)!=list(a):
                    stats['line_order']+=1
                    continue
                A=primitive(a)
                if max(Counter(y-x for x,y in combinations(A,2)).values())>5:
                    stats['line_cap']+=1
                    continue
                s=A[F[0]]+A[F[-1]]
                assert valid(A,s,O)
                lines.append(dict(A=A,s=s))
                stats['line']+=1
            else:
                assert len(Y)==2
                if max(gap_vectors(M).values())>5:
                    stats['plane_cap']+=1
                    continue
                rays=rays_of(M)
                if len(rays)!=2:
                    stats['plane_order']+=1
                    continue
                cones.append(chamber(*rays,F,O))
                stats['cone']+=1
    assert sum(stats.values())==126126
    area=sum(Fraction(data['index'],2*data['A'][-1]*data['B'][-1]) for data in cones)
    assert area==2*(Fraction(23,784)+Fraction(2,75))
    return dict(stats=stats,dimensions=dim,lines=lines,cones=cones,area=str(area))

def count(data,N):
    ans=sum(N//row['A'][-1] for row in data['lines'])
    for c in data['cones']:
        a,b,I=c['A'][-1],c['B'][-1],c['index']
        for x,y in c['residues']:
            m=N-(a*x+b*y+I-1)//I
            for i in range(0,m+1,a):
                ans+=1+(m-i)//b
        ans-=sum(N//Z[-1] for Z in c['exclusions'])
    return ans

def small(data,N):
    seen=set()
    for line in data['lines']:
        for j in range(1,N//line['A'][-1]+1):
            seen.add((tuple(j*x for x in line['A']),j*line['s']))
    for c in data['cones']:
        A,B,I,O=c['A'],c['B'],c['index'],c['outer']
        F=tuple(i for i in range(14) if i not in O)
        for x in range(1,N*I//A[-1]+1):
            for y in range(1,(N*I-x*A[-1])//B[-1]+1):
                v=tuple(a*x+b*y for a,b in zip(A,B))
                if any(a%I for a in v):
                    continue
                W=tuple(a//I for a in v)
                s=W[F[0]]+W[F[-1]]
                if valid(W,s,O):
                    assert (W,s) not in seen
                    seen.add((W,s))
    sizes=Counter(X[-1] for X,s in seen)
    for n in range(1,N+1):
        assert sum(v for L,v in sizes.items() if L<=n)==count(data,n)
    least=min(sizes)
    return dict(through=N,total=len(seen),least=least,
                primitive_minima=sorted((X,s) for X,s in seen if X[-1]==least))

if __name__=='__main__':
    data=inspect()
    data['checked']=small(data,150)
    data['counts']={n:count(data,n) for n in [50,100,150,1000,10000,100000]}
    print(json.dumps(data,indent=2,sort_keys=True))
