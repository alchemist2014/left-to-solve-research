"""Uniform prescribed spans. Exact renewal identities and finite witnesses."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, accumulate
from math import gcd,ceil
import json
import random

def mul(A,B):
    P=Counter()
    for i,x in A.items():
        for j,y in B.items():
            P[i+j]+=x*y
    return P

def proof(words,m):
    # All copies in the list have equal probability, including repeats.
    D=(-m//2,1-m//2,m//2)
    K=Counter(a-b for a in D for b in D)
    forbidden={abs(a-b) for a in K for b in K}-{0}
    P,T,A,B,C=[],Counter(),Counter(),Counter(),Counter()
    for w in words:
        assert min(w)>0
        L=sum(w)
        offsets=list(accumulate(w[:-1],initial=0))
        P.append(offsets)
        T[L]+=1
        A.update(offsets)
        B.update(L-i for i in offsets)
        C.update(y-x for x,y in combinations(offsets,2))
    W=len(words)
    M=sum(A.values())
    total=sum(map(sum,words))
    assert gcd(*T)==1 and total>9*M
    R=Counter({i:v*W for i,v in C.items()})
    R.update(mul(A,B))
    R.subtract(mul(C,T))
    degree=max(k for k,v in R.items() if v)
    cutoff=max(degree,max(T))+m
    U=Counter()
    for d in range(1,cutoff+m+1):
        U[d]=(Q(R[d],M)+sum(v*U[d-l] for l,v in T.items()))/W
    # Distinct calculation on individual states, using integer masses.
    # Conditional on an initial center the denominator starts at M.
    state=[[int(j in offsets) for j in range(sum(w))] for w,offsets in zip(words,P)]
    den=M
    for d in range(1,cutoff+m+1):
        end=sum(s[-1] for s in state)
        state=[[end]+[W*x for x in s[:-1]] for s in state]
        den*=W
        assert sum(map(sum,state))==den
        assert U[d]==Q(sum(s[j] for s,starts in zip(state,P) for j in starts),den)
    assert max(forbidden)<=cutoff and all(U[d]==0 for d in forbidden)
    H=[sum(K[e]*U[abs(d-e)] for e in K) for d in range(1,cutoff+1)]
    assert all(H[d-1]==0 for d in K if d>0)
    assert max(H)<1
    # Direct renewal calculation from a fresh word. Conditional on
    # a current state, an observation three maximum lengths away
    # is at least two maximum lengths beyond the next boundary.
    f=[]
    L=max(T)
    for i in range(3*L):
        f.append(sum((int(i in offsets) if i<sum(w) else f[i-sum(w)])
                     for w,offsets in zip(words,P))*Q(1,W))
    assert max(f[2*L:])<=Q(1,8)
    for i in range(1,cutoff+m+1):
        v=sum(int(j+i in offsets) if j+i<sum(w) else f[j+i-sum(w)]
              for w,offsets in zip(words,P) for j in offsets)*Q(1,M)
        assert v==U[i]
    return dict(m=m,words=W,centers=M,sites=total,mean=str(Q(total,M)),
                numerator_degree=degree,longest=max(T),cutoff=cutoff,peak=str(max(H)),
                attained=[i+1 for i,v in enumerate(H) if v==max(H)],
                fresh_max=str(max(f[2*L:])),vanishing=sorted(forbidden),values=list(map(str,H)))

def sample(rng,words,length):
    # Choose uniformly among all pairs of a word copy and one of its sites.
    pick=rng.randrange(sum(map(sum,words)))
    for w in words:
        if pick<sum(w): break
        pick-=sum(w)
    p=-pick
    while p<length:
        for gap in w:
            if 0<=p<length:yield p
            p+=gap
        w=rng.choice(words)

def example(words,S,m,k,n,trial):
    t=1 if n%2 else 2
    h=k//2
    N=ceil(Q(sum(map(sum,words)),sum(map(len,words)))*(h-2))
    rng=random.Random(1000000*k+1000*t+trial)
    pool=[]
    for j in range(t):
        for i in sample(rng,words,len(range(j,N,t))):
            pool.append(400+t%2+2*(j+i*t))
    if len(pool)<h-3:return
    pos=sorted(rng.sample(pool,h-3)+[200+t%2,n-m*t])
    assert pos[-1]==n-m*t and len(set(pos))==h-1
    A={t*x for x in S}
    for z in pos:
        A.update(t*x+y for x in (-m,2-m,m) for y in (-z,z))
    assert min(A)==-n and max(A)==n and all((x+n)%2==0 for x in A)
    assert len(A)==3*k+2
    X={(x+n)//2 for x in A}
    assert gcd(*X)==1
    mask=sum(1<<i for i in X)
    for d in range(1,n+1):
        if (mask&(mask>>d)).bit_count()>k+1:return
    assert max((mask&(mask>>d)).bit_count() for d in range(1,n+1))==k+1
    back=sum(1<<(n-i) for i in X)
    bad={}
    for s in range(2*n+1):
        r=back<<(s-n) if s>=n else back>>(n-s)
        a=((mask&r).bit_count()+int(s%2==0 and s//2 in X))//2
        if a>k:bad[s]=a
    assert bad=={n:k+1,n+t:k+1,n+(1-m)*t:k+1}
    assert len([x for x in X if n-x not in X])==k
    assert all(any(s-x not in X for s in bad) for x in X)
    if k<200:
        assert max(Counter(y-x for x,y in combinations(sorted(X),2)).values())==k+1
        assert bad=={s:a for s,a in Counter(x+y for x,y in
                  combinations_with_replacement(sorted(X),2)).items() if a>k}
    return dict(k=k,n=n,trial=trial,cap=k+1,marks=len(A),t=t,
                doubled_positive_centers=pos,excessive_sums=sorted(bad))

def run(words,m):
    row=proof(words,m)
    S=([-15,-13,-11,-5,1,5,13,15] if m==6 else
       [-27,-25,-23,-13,-7,-1,1,9,13,25,27])
    j=len(S)//3
    assert j in (2,3) and gcd(*(x-S[0] for x in S))==2
    sums=Counter(x+y for x,y in combinations_with_replacement(S,2))
    assert all(sums[t]==j+1 for t in (0,2,2-2*m))
    assert all(sum(t-x in S for t in (0,2,2-2*m))==2 for x in S)
    diff=Counter(y-x for x,y in combinations(S,2))
    assert all(diff[2*d]<=j+1 for d in (1,m-1,m))
    row.update(fixed=S,fixed_cap=max(diff.values()),examples=[])
    for h in (64,256,512):
        k=2*h+j-2
        start=ceil(k*Q(row['mean']))+1000
        for n in (start,start+1):
            for trial in range(1000):
                result=example(words,S,m,k,n,trial)
                if result:
                    row['examples'].append(result)
                    break
            else:raise AssertionError((k,n,'no successful sample'))
    return row

if __name__=='__main__':
    with open('/words.json') as source:
        words=json.load(source)
    print(json.dumps([run(words[key],m) for key,m in [('even',6),('odd',8)]],indent=2))
