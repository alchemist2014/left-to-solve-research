"""Compare exact two-strip optima with direct scanning of ordinary Sidon sets."""
import json
from itertools import combinations


def rulers(k):
    def visit(points, diffs):
        yield points,diffs
        for x in range(points[-1]+1 if points else 0,k):
            added=sum(1 << (x-a) for a in points)
            if not added & diffs:
                yield from visit(points+(x,),diffs|added)
    return list(visit((),0))


def profile(k):
    candidates=[]
    for a,d in rulers(k):
        prefixes=tuple(sum(x<t for x in a) for t in range(k+1))
        candidates.append((len(a),a,d,prefixes))
    candidates.sort(reverse=True)
    best=0
    witness=((),())
    for nl,left,dl,lp in candidates:
        if nl<=best:
            break
        for nr,right,dr,rp in candidates:
            if nr<=best:
                break
            if dl & dr:
                continue
            loss=min(x+nr-y for x,y in zip(lp,rp))
            if loss>best:
                best,witness=loss,(left,right)
    return best,witness


def independent(k,n):
    best=0
    for size in range(1,n+k+1):
        if size*(size-1)//2>n+k-1:
            break
        for a in combinations(range(n+k),size):
            sums={x+y for i,x in enumerate(a) for y in a[i:]}
            if len(sums)!=size*(size+1)//2:
                continue
            kept=max(sum(start<=x<start+n for x in a) for start in range(k+1))
            best=max(best,size-kept)
    return best


if __name__=='__main__':
    rows=[]
    for k in range(1,25):
        best,(left,right)=profile(k)
        if k<=7:
            for n in [2*k,2*k+1]:
                assert best==independent(k,n)
        rows.append(dict(k=k,loss=best,left=left,right=right))
    print(json.dumps(rows,indent=2))
