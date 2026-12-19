"""Finite checks for the growth theorem. No third-party packages or floating point."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement as with_diagonal
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without Python optimization")


def subsets(points):
    for n in range(len(points)+1):
        yield from combinations(points,n)


def constants():
    # The upper endpoint of the rational interval for 1/sqrt(13) suffices.
    s=Fraction(2774,10000)
    assert 13*s*s>1 and 2*s<1
    upper=(2-s)/(1-s)**2+8*(3-4*s)/(1-2*s)**2
    assert upper<80 and Fraction(169,84)<Fraction(9,4)
    assert Fraction(12,64)/(1-Fraction(13,16))==1
    for k in range(100):
        B,q=64*16**k,k+2
        assert 4*B==16**q and 8*4**k==isqrt(B)
        assert 2*q*(1+4*isqrt(B)*(q+1))<=64*(q+1)**2*4**k
    print("Exact upper bound for the coefficient of sqrt(M):",upper)


def greedy(seq,step):
    """Sorted input. The first available point is always an optimal first choice."""
    out=[]
    for a in seq:
        if not out or a-out[-1]>=step:
            out.append(a)
    return tuple(out)


def packing(points,R,B):
    """Verify the separated representative argument for a largest distance list."""
    delta=Fraction(R,4*B)
    big=greedy(points,16*R)
    fine=greedy(points,delta)
    ext=set(big)
    for x in points:
        if all(abs(x-v)>=delta for v in ext):
            ext.add(x)
    assert len(ext)<=len(fine)
    E=ext-set(big)
    reps={x:min(ext,key=lambda v:(abs(x-v),v)) for x in points}
    assert all(abs(x-y)<delta for x,y in reps.items())
    pairs={y-x:(x,y) for x,y in combinations(points,2) if R<=y-x<4*R}
    ds=greedy(sorted(pairs),Fraction(R,B))
    used=set()
    mixed={}
    for z in ds:
        x,y=map(reps.get,pairs[z])
        assert x<y and (x,y) not in used
        used.add((x,y))
        assert x in E or y in E
        if (x in E)!=(y in E):
            u,v=(x,y) if x in E else (y,x)
            assert u not in mixed
            mixed[u]=v
    n=len(ds)
    assert n<=min(4*B,len(E)**2)
    assert n*n<=4*B*(len(fine)-len(big))**2
    return n,len(fine)-len(big)


def pack_tests():
    base=(0,1,2,5,17,32,45,270,271,515,4300,65536,131072)
    count=hits=0
    for P in subsets(base):
        for B,p in ((4,2),(64,3),(1024,4)):
            assert 4*B==16**(p-1)
            total=drop=0
            for i in range(5):
                n,gap=packing(P,16**i,B)
                total+=n
                drop+=gap
                hits+=bool(n)
                count+=1
            assert drop<=p*len(P)
            assert total**2<=4*p*p*B*len(P)**2
    print("Packing:",count,"single-scale tests,",hits,"with a distance.")


def choices(A,L,X):
    groups=defaultdict(dict)
    T=L
    while 5*T<=X:
        w=next((a for a in A if 2*T<=a<4*T),None)
        if w is not None:
            row=(T,)+tuple(x for x in A if T<x<=w)
            gaps=sorted(((y-x,y) for x,y in zip(row,row[1:])),reverse=True)
            assert sum(g for g,_ in gaps)>=T
            k=0
            while gaps[13**k-1][0]*64*16**k<T:
                k+=1
                assert 13**k<=len(gaps)
            t,B=13**k,64*16**k
            selected=tuple(sorted(y for g,y in gaps[:t]))
            for a in selected:
                assert a in A and T<a<4*T
                assert all((a-v)*B>=T for v in A if v<a)
            groups[k][T]=selected
        T*=16
    return groups


def check_scales(A,L,X,restricted,stats):
    """Count all alternatives on each pair, and also test the proof with one choice."""
    groups=choices(A,L,X)
    M=sum(L<x<=X for x in A)
    by_sum=defaultdict(list)
    gen=combinations if restricted else with_diagonal
    for x,y in gen(A,2):
        if x+y<=X:
            by_sum[x+y].append((x,y))
    U=sum(len(ps)==1 and L<ps[0][0] and 64*ps[0][0]<ps[0][1] for ps in by_sum.values())
    seen=set()
    for k,rows in groups.items():
        t,B,q=13**k,64*16**k,k+2
        assert M>=t
        users=defaultdict(list)
        total=single=internal=0
        for T,V in rows.items():
            band={x for x in A if B*x>=T and x<4*T}
            lows=[R for R in rows if 4*B*R<=T]
            if not lows:
                continue
            assert all(L<x<=X for x in band)
            for y in V:
                P=band | {y-x for x in band}
                here=0
                for R in lows:
                    for a in rows[R]:
                        assert L<a and 64*a<y and y+a<=X
                        total+=1
                        pairs=by_sum[a+y]
                        assert (a,y) in pairs
                        alts=[pair for pair in pairs if pair!=(a,y)]
                        if not alts:
                            assert a+y not in seen
                            seen.add(a+y)
                            single+=1
                            stats['singletons']+=1
                            continue
                        for c,d in alts:
                            if d>y:
                                assert d<=X and d>max(T,L)
                                assert R<=B*(d-y)<4*B*R
                                stats['external']+=1
                            else:
                                assert d<y and c in band and d in band
                                assert c-(y-d)==a and c in P and y-d in P
                                stats['diagonal' if c==d else 'internal']+=1
                        c,d=alts[0]
                        if d>y:
                            users[d].append((T,y,R,a))
                        else:
                            internal+=1
                            here+=1
                assert here<=2*(q+1)*isqrt(B)*len(P)
        for uses in users.values():
            assert len({(T,y) for T,y,R,a in uses})==1
            assert len({R for T,y,R,a in uses})<=q and len(uses)<=q*t
        assert total==single+internal+sum(map(len,users.values()))
        assert internal<=4*isqrt(B)*(q+1)*t*q*M
        assert max(0,len(rows)-q)**2*t*t<=2*total
        assert total<=single+t*q*(1+4*isqrt(B)*(q+1))*M
        stats[f'k={k} pairs']+=total
    assert len(seen)<=U
    # Exact comparison with 80 sqrt(M) + (3/2) sqrt(U).
    n=sum(map(len,groups.values()))
    assert max(0,4*n*n-25600*M-9*U)**2<=960**2*M*U


def scales():
    base=(0,7,16,256,2040,2056,2072,4096,4112,32768,65536,65792,1048576,1052672)
    count=0
    for mode in (False,True):
        stats=Counter()
        for A in subsets(base):
            check_scales(A,8,5*8*16**4,mode,stats)
            count+=1
        # Two scales with 128 equal gaps each. The first successful class is k=1.
        rows=[128,128*16**3]
        for extra in (set(),{0,128*16**3*2+256}):
            A=sorted({T+j*(T//128) for T in rows for j in range(1,129)}|extra)
            check_scales(A,128,rows[-1]*5,mode,stats)
        assert stats['external'] and stats['internal'] and stats['singletons'],stats
        assert bool(stats['diagonal'])!=mode
        assert stats['k=1 pairs']==2*13**2
        print("Restricted" if mode else "With doubles",dict(stats))
    assert count==32768
    T=2048
    assert set(choices(range(T+1,2*T+1),T,5*T))=={2}
    print(count,"subset and convention combinations, plus four dense examples and a k=2 gap test.")


def example():
    marks=[x for x in range(2**16) if x.bit_count()<=2]
    assert len(marks)==1+16+16*15//2
    for gen,expected in ((with_diagonal,{0,1}),(combinations,{1,2})):
        counts=Counter(a+b for a,b in gen(marks,2) if a+b<2**16)
        assert {n for n,v in counts.items() if v==1}==expected
        assert all((n in counts)==(n.bit_count()<=4 and (n>0 or gen==with_diagonal))
                   for n in range(2**16))
    print("Binary example: both conventions, all targets through 65,535.")


if __name__=='__main__':
    constants()
    example()
    scales()
    pack_tests()
