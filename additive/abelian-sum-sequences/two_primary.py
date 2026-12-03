"""Construct and check polynomial parametrization of strict sum sequences on 2-groups."""
from itertools import product
from math import gcd, lcm, prod
from functools import reduce
import json


def tables(ms):
    xs=list(product(*map(range,ms)))
    idx={x:i for i,x in enumerate(xs)}
    add=[[idx[tuple((u+v)%m for u,v,m in zip(x,y,ms))] for y in xs] for x in xs]
    return xs,idx,add


def groups_of_characters(ms,xs):
    seen=set()
    rows=[]
    for x in xs[1:]:
        if x in seen:
            continue
        order=lcm(*(m//gcd(a,m) for a,m in zip(x,ms)))
        ks=list(range(1,order,2))
        orbit=[tuple((a*k)%m for a,m in zip(x,ms)) for k in ks]
        seen.update(orbit)
        rows.append((order,x,orbit))
    return sorted(rows)


def phases(ms, radicals, rows):
    exponent=max(ms)
    zero=tuple(0 for m in ms)

    def shoot(j, book):
        if j==len(rows):
            yield dict(book)
            return
        d, x, orbit=rows[j]
        parent=tuple((2*a)%m for a,m in zip(x,ms))
        _, pr=book[parent]
        for step in [0,d//2]:
            r=pr+step
            others={}
            for a,g in zip(range(1,d,2),orbit):
                twist=d//2 if radicals and d==exponent and a%8 in (3,5) else 0
                others[g]=(d,(r*a+twist)%d)
            yield from shoot(j+1,book | others)

    return shoot(0,{zero:(1,0)})


def profiles(ms,r,radical,book,rows,xs):
    e=max(ms)
    n=len(xs)
    mass=(r**e)*(2**(e//2) if radical else 1)
    acc=[mass]*n
    for d,x,_ in rows:
        j=book[x][1]
        deg=e//d
        for i,t in enumerate(xs):
            phase=(j-sum((a*b*d)//m for a,b,m in zip(x,t,ms)))%d
            if radical and d==e:
                if phase % (d//8):
                    continue
                residue=(phase//(d//8))%8
                if residue%2==0:
                    continue
                # Gauss sum of (2/a) modulo 8 is sqrt(8), then multiply by sqrt(2).
                acc[i] += r*(d//2)*(1 if residue in (1,7) else -1)
            else:
                term=r**deg * (2**(deg//2) if radical else 1)
                if phase==0:
                    acc[i]+=term*(d//2)
                elif phase==d//2:
                    acc[i]-=term*(d//2)
    if any(a<0 or a%n for a in acc):
        return None
    return tuple(a//n for a in acc)


def constant(f,add):
    w=[0]*len(f)
    for x,u in enumerate(f):
        if not u:
            continue
        w[add[x][x]] -= u
        for y,v in enumerate(f):
            w[add[x][y]] += u*v
    return min(w)==max(w)


def check(ms,cap,max_r):
    xs,idx,add=tables(ms)
    n=len(xs)
    e=max(ms)
    rows=groups_of_characters(ms,xs)
    outputs={tuple([0]*n)}
    counts={}
    for radical in ([False,True] if e>=8 else [False]):
        books=list(phases(ms,radical,rows))
        stats=[]
        for r in range(1,max_r+1):
            vectors=[f for b in books if (f:=profiles(ms,r,radical,b,rows,xs)) is not None]
            assert len(set(vectors))==len(vectors)
            assert all(constant(f,add) for f in vectors)
            outputs.update(vectors)
            stats.append(len(vectors))
        counts[str(radical)]=dict(phases=len(books), profiles_per_parameter=stats)
    assert max_r**e>=cap*n
    direct={f for f in product(range(cap+1), repeat=n) if constant(f,add)}
    assert direct=={f for f in outputs if max(f)<=cap}
    return dict(moduli=ms,cap=cap,parameter_through=max_r,
                direct_vectors=(cap+1)**n,direct_solutions=len(direct),families=counts)


if __name__=='__main__':
    print(json.dumps([check(*case) for case in [
        ([2,2],4,5),([2,2,2],2,4),([2,4],2,4),([4,4],1,3),
        ([2,8],1,4),([8],2,5)]],indent=2))
