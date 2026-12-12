"""Normalized integer parents of span 1 through 13 and every center with an occupied fiber."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
import json


def sums(A):
    return Counter(x+y for x,y in combinations_with_replacement(sorted(A),2))


def pack_core(F,s,g):
    pos = sorted(x for x in F if 2*x>s)
    midpoint = F-{x for x in pos}-{s-x for x in pos}
    keep = set(pos)
    for x in pos[:g]:
        keep.add(s-x)
    if len(pos)<g:
        keep.update(midpoint)
    return keep


def main():
    counts=Counter()
    for D in range(1,14):
        for mask in range(2**(D-1)):
            A={0,D}|{i for i in range(1,D) if mask & (1<<(i-1))}
            r=sums(A)
            d=Counter(y-x for x,y in combinations(sorted(A),2))
            b=max(d.values())
            for s in r:
                F={x for x in A if s-x in A}
                O=A-F
                k=len(O)
                if not k:
                    continue
                counts['marked_fibers']+=1
                for t,v in r.items():
                    if t!=s:
                        ordered=2*v-int(t%2==0 and t//2 in A)
                        assert ordered <= d[abs(t-s)]+k
                for g in range(1,5):
                    if b+k>2*g:
                        continue
                    C=O|pack_core(F,s,g)
                    assert len(C)==k+min(len(F),len(F)//2+g)
                    assert max(sums(C).values())<=g
                    counts['budget_cases']+=1
                if k==1 and b<=2:
                    target=len(F)//2+1
                    success=any(max(sums(O|set(B)).values())<=1 for B in combinations(F,target))
                    failure=(len(F)==2 and max(sums(A).values())>1)
                    assert success != failure
                    counts['cap2_single_fail' if failure else 'cap2_single_pass']+=1
    print(json.dumps(counts,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
