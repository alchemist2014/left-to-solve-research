"""Explicit real-prefix examples at cap two, implemented with integers."""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb

if not __debug__:
    raise RuntimeError('Use Python with assertions enabled.')


def make(t,r):
    assert t>=1 and r>=1
    b=[0]+[1<<i for i in range(t)]
    u=[(1<<i)-1 for i in range(t+1)]
    d=4*r*r+1
    v=[d*j+j*j for j in range(1,r+1)]
    q=4*v[-1]+1
    marks=[q*x for x in b]+[(1<<(t+1))*q+y+q*z for y in v for z in u]
    return sorted(marks)


def linear(k):
    """The finite template which gives length 3k+1."""
    assert k>=3
    # Choose r distinct offsets with unique unordered sums in
    # (13/3, 22/5). Their pair sums have distinct fractional parts
    # and never coincide with the base or single-offset translates.
    r=k-2
    d=4*r*r+1
    v=[d*j+j*j for j in range(1,r+1)]
    q=60*v[-1]+6
    offsets=[13*q//3+x for x in v]
    return sorted([j*q for j in (0,1,2,3,5,7)]+[a+j*q for a in offsets for j in (0,1,4)]
                  +[2*offsets[0]])


def verify(marks,length,k):
    assert marks[0]==0 and all(x<y for x,y in zip(marks,marks[1:]))
    counts=Counter(x+y for x,y in combinations_with_replacement(marks,2))
    assert max(counts.values())<=2
    assert len(marks)==length
    assert sum(c==1 and n<=marks[-1] for n,c in counts.items())==k
    return sum(counts.values())


if __name__=='__main__':
    pairs=0
    for t in range(1,21):
        for r in range(1,21):
            pairs+=verify(make(t,r),(t+1)*(r+1),3+comb(t,2)+r)
    print(f'Checked all 400 power-of-two examples with t,r from 1 through 20. {pairs:,} pairs.')
    pairs=sum(verify(linear(k),3*k+1,k) for k in range(3,101))
    print(f'Checked the linear family for K=3..100. {pairs:,} pairs.')
