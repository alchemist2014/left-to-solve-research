"""Exact extremal mixed-parity pair count for every ruler length up to 48."""
from itertools import combinations
import json


def profile(limit):
    value = [0]*(limit+1)
    example = [()]*(limit+1)
    def visit(a,occupied,even,odd):
        length = a[-1]+1
        if even*odd > value[length]:
            value[length],example[length] = even*odd,a
        for x in range(length,limit):
            new_differences = sum(1 << (x-y) for y in a)
            if occupied & new_differences == 0:
                visit(a+(x,),occupied | new_differences,even+(x%2==0),odd+x%2)
    visit((0,),0,1,0)
    for m in range(1,limit+1):
        if value[m]<value[m-1]:
            value[m],example[m]=value[m-1],example[m-1]
    return [dict(length=m,maximum=value[m],witness_zero_based=example[m] or (0,))
            for m in range(1,limit+1)]


def independent_small(m):
    # Replicate using unnormalised subset sums, including doubled elements.
    best=0
    for size in range(1,m+1):
        for a in combinations(range(m),size):
            sums={x+y for i,x in enumerate(a) for y in a[i:]}
            if len(sums)==size*(size+1)//2:
                odd=sum(x%2 for x in a)
                best=max(best,odd*(size-odd))
    return best


if __name__=='__main__':
    rows=profile(48)
    for r in rows[:16]:
        assert r['maximum']==independent_small(r['length'])
    print(json.dumps(rows,indent=2))
