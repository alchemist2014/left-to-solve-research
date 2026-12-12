"""Exact tests of the square-modulus replacement. Python 3.9+."""
import functools, itertools, json, math

def colors(q,D,p):
    assert q>=2 and p>1 and D>0 and (p-1)%D==0
    assert all(D%d==0 for d in range(1,q))
    return [{x*(D+i*p) % (p*p) for x in range(-D,p+D)} for i in range(1,q+1)]

def sweep():
    params={(q,D,t*D+1) for q in range(2,8) for c in [1,2,3]
            for D in [c*math.lcm(*range(1,q))] for t in range(1,9) if t*D+1<=125}
    params.update([(2,2,349),(3,2,37),(4,6,61)])
    covers=targets=0
    for q,D,p in sorted(params):
        L=p*p
        for A,B in itertools.combinations(colors(q,D,p),2):
            for e,f in itertools.product([-1,1],repeat=2):
                residues={(e*x+f*y)%L for x in A for y in B}
                assert len(residues)==L
                covers+=1
                targets+=L
    return dict(triples=len(params),signed_covers=covers,residue_targets=targets)

def interval(a,D,p,m,pad=False,direct=False):
    q=len(a)
    L=p*p
    b=(p+q-1)//q
    t=(L+b-1)//b
    K=(m+min(a)-1)//min(a)
    P=[1+K*i for i in a]
    W=1+2*(m-1)*max(P)
    assert all(x%(x-y)==0 for x,y in itertools.permutations(a,2))
    R=max(abs(x//(x-y)) for x,y in itertools.permutations(a,2))
    assert m>2*R
    tags=[5,4] if pad else [3**i for i in range(1,q+1)]
    def reflect(X):
        return {L-1-x for x in X}
    low=set(range(b))
    high=set(range(0,L,b))
    U=[c|low|reflect(low) for c in colors(q,D,p)]
    V=[u|high|reflect(high) for u in U]
    E=[*U,*V]
    B={W*tags[i]+P[i]*x:i+q*int(x<R or x>=m-R) for i in range(q) for x in range(m)}
    assert len(B)==q*m
    start=sum(len(E[i]) for i in B.values())
    if pad:
        assert q==2 and D==2 and 2*R*7*q<=m and p+2*D+2*b+2*t<=7*p
        assert 2*max(a)<=3*min(a) and max(P)<=2*m
        n=(q+4)*m*(p+1)
        assert (q+4)*m*p<n<=(q+4)*m*(p+D)
        y=W*tags[0]
        assert B[y]==q and 0<n-start<=L-len(V[0])
        E.append(V[0]|set(itertools.islice((x for x in range(L) if x not in V[0]),n-start)))
        B[y]=2*q
    else:
        n=start
    assert sum(len(E[i]) for i in B.values())==n
    assert all(0<=min(X)<=max(X)<L for X in E)
    full=(1<<(2*L-1))-1
    @functools.lru_cache(None)
    def mask(i,e,j,f):
        # Two padded points contain the original two special sets, a full subcover.
        if i==j==2*q:
            assert mask(q,e,q,f)==full
            return full
        X,Y=sorted((E[i] if e>0 else reflect(E[i]),E[j] if f>0 else reflect(E[j])),key=len)
        raw=bytearray((L+7)//8)
        for y in Y:
            raw[y//8]|=1<<(y%8)
        right=int.from_bytes(raw,'little')
        bits=0
        for x in X:
            bits|=right<<x
        if i>=q or j>=q:
            assert bits==full
        return full if bits==full else bits
    records=[]
    for e,f in itertools.product([-1,1],repeat=2):
        masks={}
        for x,i in B.items():
            for y,j in B.items():
                d=e*x+f*y
                M=mask(i,e,j,f)
                masks[d]=M if d not in masks or M is full else masks[d]|M
        holes=0
        for d,M in masks.items():
            if M!=full:
                holes+=(2*L-1)-M.bit_count()
                assert M|(masks.get(d-1,0)>>L)|((masks.get(d+1,0)<<L)&full)==full
        ds=sorted(masks)
        sizes=[2*L-1]
        for left,right in zip(ds,ds[1:]):
            if right==left+1:
                sizes[-1]+=L
            else:
                sizes.append(2*L-1)
        if direct:
            A={L*y+u for y,i in B.items() for u in E[i]}
            assert len(A)==n<1500
            offset=((e<0)+(f<0))*(L-1)
            assert {e*x+f*y for x in A for y in A}=={L*d+z-offset for d in ds for z in range(2*L-1)}
        records.append(dict(signs=[e,f],blocks=len(sizes),cardinality=sum(sizes),
                            shortest=min(sizes),needed_neighbors=holes))
    return dict(a=a,D=D,p=p,m=m,L=L,R=R,steps=P,n=n,padded=n-start,direct=direct,records=records)

if __name__=='__main__':
    runs=[interval([2,3],1,8,7,direct=True),interval([2,3],2,349,85,pad=True),
          interval([2,3,4],2,37,15),interval([12,14,15,16],6,61,35)]
    print(json.dumps(dict(sweep=sweep(),instances=runs,identities=sum(len(i['records']) for i in runs),
                          needed_neighbors=sum(t['needed_neighbors'] for i in runs for t in i['records'])),
                     sort_keys=True,indent=2))
