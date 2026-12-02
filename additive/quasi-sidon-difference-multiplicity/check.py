"""Enumerate representation triples, collision charges, and reflection covers."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
import json


def check(a, covers):
    n = len(a)
    sums = Counter(x+y for x,y in combinations_with_replacement(a,2))
    d = n*(n+1)//2-len(sums)
    diff = defaultdict(list)
    for x,y in combinations(a,2):
        diff[y-x].append(x)
    s2=sum(max(0,len(xs)-2) for xs in diff.values())
    assert s2 == 0 or d >= 3
    assert s2 <= 1 or d >= 5
    triangles = [(t,xs[i:i+3]) for t,xs in diff.items() for i in range(0,len(xs)-2,3)]
    assert s2<=3*len(triangles)
    # These are candidate summand pairs, including touched pairs with a middle double.
    fiber=lambda x,y: (min(x,y),max(x,y))
    threshold_tests=0
    charged=0
    nested=0
    for threshold in range(1,max(sums.values())+1):
        high={s for s,m in sums.items() if m>threshold}
        by_collision=Counter()
        by_edge=set()
        heavy=0
        low=0
        for t,xs in triangles:
            centers=[x+y+t for x,y in combinations(xs,2)]
            if all(c in high for c in centers):
                heavy+=1
                for i,x in enumerate(xs):
                    y,z=[v for j,v in enumerate(xs) if j!=i]
                    m=(x+y+t)+(x+z+t)-(y+z+t)
                    assert m==2*x+t
                    assert (x,x+t) not in by_edge
                    by_edge.add((x,x+t))
            else:
                low+=1
                x,y=next((i,j) for i,j in combinations(xs,2) if i+j+t not in high)
                p,q=sorted([fiber(x,y+t),fiber(y,x+t)])
                assert p!=q and sum(p)==sum(q)
                by_collision[(p,q)]+=1
        candidates={x+y-z for x,y in combinations_with_replacement(high,2) for z in high}
        assert len(by_edge)==3*heavy
        assert all(sum(pair) in candidates for pair in by_edge)
        assert max(by_collision.values(),default=0)<=2
        assert 3*heavy<=len(candidates)+d and low<=threshold*d
        assert s2<=3*threshold*d+len(high)**3+d
        threshold_tests+=1
        charged+=low
        nested+=heavy
    cover_tests=0
    if covers:
        membership={v:{x for x in a if v-x in a} for v in sums}
        for size in (1,2):
            for centers in combinations(membership,size):
                rem=n-len(set().union(*(membership[c] for c in centers)))
                sb=sum(max(0,len(xs)-2*size) for xs in diff.values())
                assert sb<=2*size*d+n*rem
                cover_tests+=1
    return threshold_tests,charged,nested,cover_tests


def main():
    totals=[0]*4
    sets=0
    for d in range(2,14):
        for mask in range(1,1<<(d-1)):
            a=[0]+[x for x in range(1,d) if (mask>>(x-1))&1]+[d]
            for i,v in enumerate(check(a,d<=9)):
                totals[i]+=v
            sets+=1
    onset = []
    for a in [[0,1,2,3],[0,1,10,11,100,101,1000,1010]]:
        u=Counter(x+y for x,y in combinations_with_replacement(a,2))
        r=Counter(y-x for x,y in combinations(a,2))
        onset.append(dict(marks=a,deficit=sum(v-1 for v in u.values()),excess=sum(max(0,v-2) for v in r.values())))
    assert [(row['deficit'],row['excess']) for row in onset] == [(3,1),(5,2)]
    print(json.dumps(dict(onset=onset,sets=sets,maximum_diameter=13,thresholds=totals[0],
                          low_triangles=totals[1],high_triangles=totals[2],cover_tests=totals[3]),indent=2))


if __name__=='__main__':
    main()
