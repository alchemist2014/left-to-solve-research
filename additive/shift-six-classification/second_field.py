"""Independent complete-factor and companion-matrix audit of the sharp rank threshold."""
from functools import lru_cache
from itertools import combinations
from math import prod,gcd,isqrt
from pathlib import Path
import argparse,json
from collections import Counter
import subprocess

@lru_cache(None)
def factorint(n):
    vals=subprocess.check_output(['/usr/bin/factor',str(n)],text=True).split(':',1)[1].split()
    factors=Counter(map(int,vals))
    assert prod(p**e for p,e in factors.items())==n and all(isprime(p) for p in factors)
    return factors

@lru_cache(None)
def isprime(p):
    if p<2:return False
    if p<=100000:return all(p%i for i in range(2,isqrt(p)+1))
    # Pocklington with F=p-1 fully factored. Each prime divisor may
    # use its own witness. All factor leaves are verified recursively.
    for q in factorint(p-1):
        if not any(pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1
                   for a in range(2,min(p,5000))):
            return False
    return True

def nextprime(n):
    n+=1
    while not isprime(n):n+=1
    return n

def parts(factors,limit):
    def recurse(i,blocks):
        if i==len(factors):
            if len(blocks)>1: yield tuple(tuple(z) for z in blocks)
            return
        x=factors[i]
        for j in range(len(blocks)):
            blocks[j].append(x)
            yield from recurse(i+1,blocks)
            blocks[j].pop()
        if len(blocks)<limit:
            yield from recurse(i+1,blocks+[[x]])
    yield from recurse(0,[])

def mm(A,B,l):
    a,b,c,d=A;e,f,g,h=B
    return ((a*e+b*g)%l,(a*f+b*h)%l,(c*e+d*g)%l,(c*f+d*h)%l)

def mpow(a,k,p):
    b=(1,0,0,1)
    while k:
        if k&1:b=mm(b,a,p)
        a=mm(a,a,p)
        k//=2
    return b

@lru_cache(None)
def actual(a,b,even,l,x0):
    assert isprime(a) and isprime(b) and isprime(l)
    assert a!=b and l!=b and x0!=1 and pow(x0,a,l)==1
    x=1;res=1
    for j in range(a):
        inv=pow(x,-1,l)
        if even: A,B,C=x+inv,2,x+inv
        else:    A,B,C=1+inv,x+inv,1+x
        A%=l
        assert A
        invA=pow(A,-1,l)
        U=(0,-C*invA%l,1,-B*invA%l)
        e,f,g,h=mpow(U,b,l)
        res=res*pow(A,b,l)*((e-1)*(h-1)-f*g)%l
        x=x*x0%l
    return res,6*pow(2,a+b-2,l)%l

def canonical(blocks):
    return tuple(sorted(tuple(sorted(block)) for block in blocks))

def main(ref_path):
    external=json.loads(Path(ref_path).read_text())['ranks']
    counts={'full_rank_factorizations':0,'even_k_partitions':0,'odd_k_partitions':0,
            'large_q_partitions':0,'finite_partitions':0,'prime_pairs_checked':0}
    finite_keys=set(); paired=set();rows=[]
    for n in range(7,64):
        M=2**(n-1)+3;limit=400*(n*n+3)
        fac={int(p):int(e) for p,e in factorint(M).items()}
        assert all(isprime(p) for p in fac) and prod(p**e for p,e in fac.items())==M
        counts['full_rank_factorizations']+=1
        row=external[str(n)]
        reported={(v['even_k'],canonical(v['group_prime_bases'])):v['witness']
                  for v in row.get('finite_tests',[])}
        expected=set()
        for even in (False,True):
            for blocks in parts(sorted(fac),2 if even else 3):
                counts['even_k_partitions' if even else 'odd_k_partitions']+=1
                q=max(prod(p**fac[p] for p in block) for block in blocks)
                if q>limit:counts['large_q_partitions']+=1;continue
                key=(even,canonical(blocks)); expected.add(key)
                assert key in reported,(n,key)
                a,b,l,x,vref,pref=reported[key]
                assert any(a in L and b in R or b in L and a in R for L,R in combinations(blocks,2))
                v,p=actual(a,b,even,l,x)
                assert v==vref and p==pref and v!=p,(n,even,blocks,v,p)
                # Use a different prime field and root as an independent check.
                candidate=max(100,l)
                for attempt in range(20):
                    candidate=nextprime(candidate)
                    while candidate%a!=1 or candidate==b:candidate=nextprime(candidate)
                    gen=next(y for z in range(2,candidate) if (y:=pow(z,(candidate-1)//a,candidate))!=1)
                    v1,p1=actual(a,b,even,int(candidate),gen)
                    if v1!=p1:break
                assert v1!=p1
                paired.add((a,b,even))
                finite_keys.add((n,key))
                rows.append([n,even,blocks,a,b,int(candidate),v1,p1,v1!=p1])
        assert set(reported)==expected,(n,set(reported)-expected)
    counts['finite_partitions']=len(finite_keys)
    counts['prime_pairs_checked']=len(paired)
    return dict(counts=counts,second_field_contradictions=sum(r[-1] for r in rows),
                second_field_witnesses=rows)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('certificate');a=p.parse_args()
    print(json.dumps(main(a.certificate),indent=2))
