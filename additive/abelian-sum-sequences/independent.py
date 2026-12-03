"""Compare exact phase parametrization with honest enumeration of index-pair sums."""
from itertools import combinations_with_replacement, product
from math import gcd, lcm
from collections import Counter
import json


def geometry(factors):
    points = list(product(*(range(m) for m in factors)))
    index = {g:i for i,g in enumerate(points)}
    add = [[index[tuple((x+y)%m for x,y,m in zip(a,b,factors))] for b in points] for a in points]
    return points,add


def templates(factors):
    pts,_=geometry(factors)
    e=max(factors)
    seen=set()
    blocks=[]
    for g in pts[1:]:
        if g in seen:
            continue
        h=lcm(*(m//gcd(x,m) for x,m in zip(g,factors)))
        orbit={tuple((a*u)%m for a,m in zip(g,factors)):u for u in range(1,h,2)}
        seen.update(orbit)
        evaluations=[sum(x*y*(e//m) for x,y,m in zip(g,z,factors))%(e) for z in pts]
        assert all(x%(e//h)==0 for x in evaluations)
        blocks.append((h,g,orbit,[x//(e//h) for x in evaluations]))
    blocks.sort()
    lookup={x:(i,u) for i,(_,_,orbit,_) in enumerate(blocks) for x,u in orbit.items()}
    parents=[None if h==2 else lookup[tuple(2*v%m for v,m in zip(g,factors))]
             for h,g,_,_ in blocks]
    return e,pts,blocks,parents


def solve(T,t,b):
    e,pts,blocks,parents=T
    d=t**e*b**(e//2)
    answers=set()
    for choices in product((0,1),repeat=len(blocks)):
        values=[d]*len(pts)
        phase=[]
        for i,((h,_,_,evaluations), parent) in enumerate(zip(blocks,parents)):
            base=0 if parent is None else phase[parent[0]]*parent[1]%(h//2)
            j=base+(h//2)*choices[i]
            phase.append(j)
            for x,v in enumerate(evaluations):
                n=(j-v)%h
                if b==2 and h==e:
                    scaled=n//(e//8)
                    if n%(e//8)==0 and scaled%2:
                        values[x]+=t*(e//2)*(1 if scaled%8 in (1,7) else -1)
                else:
                    c = (h//2 if n==0 else -(h//2) if n==h//2 else 0)
                    values[x]+=c*t**(e//h)*b**(e//(2*h))
        if all(y>=0 and y%len(pts)==0 for y in values):
            answers.add(tuple(y//len(pts) for y in values))
    return answers


def complete_check(factors,length):
    pts,add=geometry(factors)
    answers=set()
    n=len(pts)
    if length*(length-1)%(2*n):
        return answers
    cap=length*(length-1)//(2*n)
    counts=[0]*n
    labels=[]
    multiplicities=[0]*n
    def visit(lo):
        if len(labels)==length:
            assert all(v==cap for v in counts)
            answers.add(tuple(multiplicities))
            return
        for y in range(lo,n):
            new=[add[x][y] for x in labels]
            for v in new:counts[v]+=1
            if all(counts[v]<=cap for v in new):
                multiplicities[y]+=1
                labels.append(y)
                visit(y)
                labels.pop()
                multiplicities[y]-=1
            for v in new:counts[v]-=1
    visit(0)
    return answers


def lift(projected,h):
    out=set()
    for b in projected:
        rem=[a%h for a in b]
        if sum(rem)>1: continue
        locations=range(h) if any(rem) else (None,)
        for v in locations:
            out.add(tuple(a//h+int(a%h==1 and v==j) for a in b for j in range(h)))
    return out


def totals(T,limit):
    e=T[0]
    out={}
    for b in (1,2) if e>=8 else (1,):
        for t in range(1,limit+1):
            d=b**(e//2)*t**e
            if d>limit:break
            out[d]=solve(T,t,b)
    return out


def verify_generated(factors,vectors):
    _,add=geometry(factors)
    for a in vectors:
        counts=[0]*len(a)
        for i,x in enumerate(a):
            counts[add[i][i]]+=x*(x-1)//2
            for j in range(i):
                counts[add[i][j]]+=x*a[j]
        assert len(set(counts))==1


def main():
    output={}
    for factors,odd,lim in [((2,),1,16),((2,2),1,12),((2,2,2),1,9),((4,),1,16),
                            ((4,2),1,16),((8,),1,16),((2,),3,14),((2,2),3,12)]:
        T=templates(factors)
        dvals=totals(T,lim)
        groups=factors+((odd,) if odd>1 else ())
        results={}
        for d in range(1,lim+1):
            projected=dvals.get(d,set())
            actual=complete_check(groups,d)
            pred=lift(projected,odd) if odd>1 else projected
            assert pred==actual, (groups,d,pred^actual)
            if actual:results[d]=len(actual)
        output[str(groups)]={'lengths_through':lim,'nonempty_solution_counts':results}
    odd_vectors=0
    for factors in [(2,), (2,2), (2,2,2), (4,2), (4,4), (8,2)]:
        T=templates(factors)
        e,pts,_,_=T
        n=len(pts)
        for t in range(1,26,2):
            outputs=solve(T,t,1)
            d=t**e
            allowed=d*(d-1)%(2*n)==0
            assert len(outputs)==(n if allowed else 0)
            if allowed:
                sigma=1 if t==1 or (t-1)%4==0 else -1
                a=[t**(e//(2**j)) for j in range(e.bit_length())]
                a[-1]*=sigma
                shells=[{tuple((g*2**j)%m for g,m in zip(v,factors)) for v in pts}
                        for j in range(e.bit_length()-1)]
                diffs=[u-v for u,v in zip(a,a[1:])]
                assert all(delta%len(shell)==0 for delta,shell in zip(diffs,shells))
                counts={v:(a[-1] if v==pts[0] else 0)+sum(
                    delta//len(shell) for delta,shell in zip(diffs,shells) if v in shell)
                    for v in pts}
                translations={tuple(counts[tuple((g-d)%m for g,d,m in zip(v,offset,factors))]
                                  for v in pts) for offset in pts}
                assert translations==outputs
                odd_vectors+=len(outputs)
    families={}
    for factors in [(8,2),(4,4),(2,2,2)]:
        T=templates(factors)
        for b in (1,2) if T[0]>=8 else (1,):
            for t in (1,2,3,4):
                a=solve(T,t,b)
                verify_generated(factors,a)
                families[str((factors,b,t))]=len(a)
    print(json.dumps({'all_length_exhaustions':output,'odd_shell_vectors_checked':odd_vectors,'phase_families_checked':families},indent=2))


if __name__=='__main__':
    main()
