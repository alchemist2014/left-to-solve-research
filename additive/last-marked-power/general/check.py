from itertools import combinations
import json

def scan(h,n,c):
    K=2**(n-1)
    M=K+c
    N=2*M
    universe=(1<<N)-1
    def add(bits,a):
        shift=((bits<<a)&universe)|(bits>>(N-a))
        return 0 if shift&bits else bits|shift
    total=0
    exact=0
    oddtop=0
    bad=0
    for mask in range(2**h):
        run=[2**i+M*((mask>>i)&1) for i in range(h)]
        pool=sorted(set(range(1,N))-{M,*run})
        bits=1
        for a in run:
            bits=add(bits,a)
        for ext in combinations(pool,n-h):
            total+=1
            later=bits
            for a in ext:
                later=add(later,a)
            if not later:
                continue
            exact+=1
            if run[-1]%2:
                oddtop+=1
                if sum(a%2 for a in (*run,*ext))>1:
                    bad+=1
    assert (bad==0)==(c<2**(h-2)),(h,n,c,bad)
    return total,exact,oddtop,bad

def family(h,n,c):
    b=2**(h-1)
    M=2**(n-1)+c
    S=[(a+M if a==b//2 else a) for a in (2**i for i in range(n-1))]+[M+b]
    seen={0}
    assert M not in S and len(set(S))==n and sum(x%2 for x in S)==3
    for a in S:
        more={(x+a)%(2*M) for x in seen}
        assert not (more&seen)
        seen|=more
    assert len(seen)==2**n
    return len(seen)

rows=[(h,n,c,*scan(h,n,c)) for h in range(3,6) for n in range(h,h+3) for c in range(1,12,2)]
families=[family(h,n,c) for h in range(3,10) for n in range(h,14) for c in sorted({2**(h-2)+1,2**(h-1)-1,2**(h-1)+1,2**n+1})]
print(json.dumps(dict(rows=rows,below_totals=[sum(r[i] for r in rows if r[2]<2**(r[0]-2)) for i in range(3,7)],above_totals=[sum(r[i] for r in rows if r[2]>=2**(r[0]-2)) for i in range(3,7)],families=len(families),family_sums=sum(families))))
