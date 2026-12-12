"""Finite direct test of signed interval identities, independent of the author's software."""
import collections
import functools
import itertools
import json
import math

def det(rows):
    if not rows:
        return 1
    return sum((-1)**i * a * det([r[:i] + r[i+1:] for r in rows[1:]])
               for i,a in enumerate(rows[0]))

def matrix_parameters(q,h):
    cols=range(1,q+1)
    vs=[[[i**j for i in pick] for j in range(h)] for pick in itertools.combinations(cols,h)]
    D=math.lcm(math.factorial(h),*(det(rows) for rows in vs))
    H=0
    for rows in vs:
        # Sign switches conjugate the resulting matrix by a diagonal sign matrix.
        for i in range(h):
            cofs=[(-1)**(i+j) * det([r[:i]+r[i+1:] for r in rows[:j]+rows[j+1:]]) for j in range(h)]
            nums=[sum(cofs[j]*D*j*rows[j][k] for j in range(h)) for k in range(h)]
            assert all(x % det(rows)==0 for x in nums)
            H=max(H,sum(abs(x) for x in nums)//det(rows))
    return D,H

def ceildiv(x,y):
    return -(-x//y)

def case(a,h,p,m,pad=False,direct=False):
    q=len(a)
    D,H=matrix_parameters(q,h)
    assert p % D == 1
    moduli=[p+j*D for j in range(h)]
    L=math.prod(moduli)
    b=ceildiv(p,q)
    t=ceildiv(L,b**(h-1))
    def reflect(xs):
        return xs | {L-1-x for x in xs}
    f=reflect({x*b**j for x in range(b) for j in range(h-1)})
    g=reflect({x*b**(h-1) for x in range(t)})
    digits={}
    for i in range(q):
        v=sum((i+1)**j*(L//u)*pow(L//u,-1,u) for j,u in enumerate(moduli))%L
        assert all(v % u == (i+1)**j % u for j,u in enumerate(moduli))
        C={x*v % L for x in range(-H,p+H)}
        for cat,X in enumerate((C,C|f,C|f|g)):
            assert 0 <= min(X) <= max(X) < L
            digits[i,cat,1]=sorted(X)
            digits[i,cat,-1]=sorted(L-1-x for x in X)
    K = ceildiv(m,min(a)) if h==2 else 1+h*m*max(a)**(h-1)
    P = [sum((K*i)**j for j in range(h)) for i in a]
    W = 1+h*(m-1)*max(P)
    coeff={}
    for pick in itertools.combinations(range(q),h):
        c={}
        for i in pick:
            assert all(a[j]%(a[j]-a[i])==0 for j in pick if i!=j)
            c[i]=math.prod(a[j]//(a[j]-a[i]) for j in pick if i!=j)
        assert sum(c[i]*P[i] for i in pick)==1
        coeff[pick]=c
    R=(h-1)*max(abs(y) for c in coeff.values() for y in c.values())
    assert m>2*R
    tags=[(h+1)**(i+1) for i in range(q)]
    if pad:
        assert h==q==2 and max(a)*q <= min(a)*(q+1)
        tags=[5,4] # CRT 1,2 mod 2 and 2,1 mod 3
        assert 2*R*7*q <= m and p>=40 and p+2*H+2*b+2*t <= 7*p
        assert max(P)*q <= (q+2)*m and L*q <= (q+1)*p*p
    B=[(W*tags[i]+P[i]*x,i,2 if x<R or x>=m-R else 1,x) for i in range(q) for x in range(m)]
    assert len({y for y,_,_,_ in B})==q*m
    n=sum(len(digits[i,typ,1]) for _,i,typ,x in B)
    start=n
    if pad:
        n=(q+2*h)*m*(p+1)
        assert (q+2*h)*m*p < n <= (q+2*h)*m*(p+D)
        y,i,typ,x=B[0]
        more=n-start
        assert 0<more<=L-len(digits[i,typ,1])
        prior=set(digits[i,typ,1])
        expanded=sorted(prior | set(itertools.islice((j for j in range(L) if j not in prior),more)))
        digits[i,3,1]=expanded
        digits[i,3,-1]=sorted(L-1-x for x in expanded)
        B[0]=(y,i,3,x)
        assert sum(len(digits[i,typ,1]) for _,i,typ,x in B)==n
    width=h*(L-1)+1
    full=(1<<width)-1
    @functools.lru_cache(None)
    def convolution(types):
        # The least possible signed sum maps to bit zero. Shifts enumerate all digits.
        x=1
        for i,typ,sgn in sorted(types,key=lambda k:-len(digits[k])):
            ys=digits[i,typ,sgn]
            if x==1:
                raw=bytearray((L+7)//8)
                for u in ys:
                    raw[u//8]|=1<<(u%8)
                x=int.from_bytes(raw,'little')
            elif typ==3:
                # Two padded operands, both special. A direct subcover suffices.
                x=convolution(tuple(sorted((c,min(k,2),s) for c,k,s in types)))
                assert x==full
                return full
            else:
                new=0
                for u in ys:
                    new|=x<<u
                x=new
        assert 0<x<=full
        if any(t>=2 for _,t,_ in types):
            assert x==full
        return full if x==full else x
    covers=0
    carries=collections.Counter()
    low=(1<<L)-1
    for pick,c in coeff.items():
        for signs in itertools.product((-1,1),repeat=h):
            mask=convolution(tuple((i,0,s) for i,s in zip(pick,signs)))
            buckets=[(mask>>(j*L)) & low for j in range(h)]
            assert functools.reduce(int.__or__,buckets)==low
            covers+=1
            # Enumerate every distinct possible carry between target and witness.
            for j,bucket in enumerate(buckets):
                for l in range(h):
                    count=(bucket & ((full>>(l*L))&low)).bit_count()
                    if count:
                        move=[-(j-l)*c[i]*s for i,s in zip(pick,signs)]
                        assert max(map(abs,move))<=R
                        assert sum(d*P[i]*s for i,d,s in zip(pick,move,signs))==l-j
                        carries[j-l]+=count
    assert len(carries)==2*h-1
    records=[]
    for r in range(h+1):
        s=h-r
        sums={}
        stats=collections.Counter()
        for pos in itertools.combinations_with_replacement(B,r):
            for neg in itertools.combinations_with_replacement(B,s):
                d=sum(z[0] for z in pos)-sum(z[0] for z in neg)
                types=tuple(sorted([(i,typ,1) for _,i,typ,x in pos]+[(i,typ,-1) for _,i,typ,x in neg]))
                cat='repeat' if len({x[0] for x in types})<h else 'endpoint' if any(x[1]>=2 for x in types) else 'interior'
                stats[cat]+=1
                mask=convolution(types)
                cur=sums.get(d)
                if cur is None or mask is full:
                    sums[d]=mask
                elif cur is not full:
                    combined=cur|mask
                    sums[d]=full if combined==full else combined
        assert sum(stats.values())==math.comb(len(B)+r-1,r)*math.comb(len(B)+s-1,s)
        assert all(stats[k]>0 for k in ('repeat','endpoint','interior'))
        missing=collections.Counter()
        for d,mask in sums.items():
            if mask is full:
                continue
            missing['coarse_centers']+=1
            missing['targets']+=width-mask.bit_count()
            covered=mask
            for j in range(1,h):
                covered |= sums.get(d-j,0)>>(L*j)
                covered |= (sums.get(d+j,0)<<(L*j))&full
            assert covered==full
        assert len(sums)>=math.comb(q,h)*math.comb(h,r)*m**h
        ds=sorted(sums)
        lengths=[width]
        for left,right in zip(ds,ds[1:]):
            gap=(right-left)*L
            if gap<=width:
                lengths[-1]+=gap
            else:
                lengths.append(width)
        assert sum(lengths)>=len(sums)*L and min(lengths)>=width
        if direct:
            assert h==2 and n<1500
            marks={L*y+x for y,i,typ,_ in B for x in digits[i,typ,1]}
            assert len(marks)==n
            signs=(1,)*r+(-1,)*s
            actual={signs[0]*x+signs[1]*y for x in marks for y in marks}
            expected={L*d+z for d in ds for z in range(-s*(L-1),r*(L-1)+1)}
            assert actual==expected and len(actual)==sum(lengths)
            assert sum(x-1 not in actual for x in actual)==len(lengths)
        records.append(dict(r=r,s=s,coarse_multisets=stats,distinct_coarse_sums=len(sums),needs_neighbors=missing,
                            cardinality=sum(lengths),blocks=len(lengths),shortest=min(lengths)))
    return dict(direct=direct,a=a,h=h,q=q,p=p,m=m,D=D,H=H,L=L,R=R,steps=P,tags=tags,K=K,initial_size=start,added=n-start,
                final_size=n,ordinary=[len(digits[i,1,1]) for i in range(q)],special=[len(digits[i,2,1]) for i in range(q)],
                covers=covers,carry_options=carries,records=records)
if __name__=='__main__':
    data=[case([2,3],2,349,85,True),case([2,3,4],2,37,15),case([2,3,4],3,31,35),case([2,3],2,7,7,direct=True)]
    records=[r for c in data for r in c['records']]
    total=dict(covers=sum(c['covers'] for c in data),identities=len(records),
               multisets=sum(sum(r['coarse_multisets'].values()) for r in records),
               missing_targets=sum(r["needs_neighbors"].get("targets",0) for r in records))
    print(json.dumps(dict(total=total,instances=data),sort_keys=True,indent=2))
