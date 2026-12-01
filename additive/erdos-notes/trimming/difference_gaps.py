"""Enumerate positive differences after every cut of every small cyclic Sidon set."""
from itertools import combinations
import json


def ordinary_gaps(a):
    diffs=sorted(y-x for x,y in combinations(a,2))
    return [y-x for x,y in zip(diffs,diffs[1:])]


def main():
    sets=cuts=large=0
    for v in range(7,36):
        for k in range(3,1+int(v**0.5)+1):
            if k*(k-1)>v-1:
                break
            for tail in combinations(range(1,v),k-1):
                a=(0,)+tail
                if len({(x-y)%v for x in a for y in a if x!=y})!=k*(k-1):
                    continue
                sets+=1
                g=[(a[(i+1)%k]-x)%v for i,x in enumerate(a)]
                scores=[]
                for i in range(k):
                    start=a[(i+1)%k]
                    b=sorted((x-start)%v for x in a)
                    last=ordinary_gaps(b)[-1]
                    assert last==min(g[(i-1)%k],g[(i+1)%k])
                    scores.append(last)
                cuts+=k
                for t in range(1,k+1):
                    assert sum(x>=t for x in scores)>=k-2*(t-1)
                component_count=1 if k%2 else 2
                threshold=k-component_count*((k//component_count)//2)
                assert max(scores)>=threshold
                large=max(large,max(scores))
    windows=0
    for k in range(3,8):
        for tail in combinations(range(1,20),k-1):
            a=(0,)+tail
            differences={y-x for x,y in combinations(a,2)}
            if len(differences)!=k*(k-1)//2:
                continue
            d=max(a)
            peak=max(ordinary_gaps(a))
            for length in range(1,d//2+1):
                left=sum(x<=length for x in a)
                right=sum(x>=d-length for x in a)
                assert peak*(1+left*right)>=length
                windows+=1
    return dict(moduli=[7,35],sets_with_zero=sets,marked_cuts=cuts,
                largest_terminal_gap=large,ordinary_window_checks=windows)


if __name__=='__main__':
    print(json.dumps(main(),indent=2))
