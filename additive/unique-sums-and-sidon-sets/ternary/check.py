"""Finite checks in the two-singleton classification. Python 3.10+.

All printed scales are for least positive mark 2, except internal array
indices j representing the even offsets 2*j. No solver is required.
"""
from collections import Counter
from itertools import combinations_with_replacement
from functools import lru_cache

if not __debug__:
    raise RuntimeError('Keep assertions enabled.')


def powers(n):
    a=1
    while a<=n:
        yield a
        a*=3


def ternary(limit):
    return {0} | {x+y for x,y in combinations_with_replacement(powers(limit),2) if x+y<=limit}


@lru_cache(None)
def shape(n):
    assert n>=0
    weight=twos=0
    while n:
        n,r=divmod(n,3)
        weight+=r
        twos+=int(r==2)
    return weight,twos


def count(n):
    """Unordered pairs in the full model, including repetitions."""
    if n in (0,2):
        return 1
    weight,twos=shape(n)
    if weight==2:
        return 2 if twos or n%3 else 3
    if weight==4:
        return 2 if twos else 3
    return 0


def test_formula(limit):
    s=ternary(limit)
    totals=Counter(x+y for x,y in combinations_with_replacement(s,2))
    for n in range(limit+1):
        assert (n in s)==(n==0 or shape(n)[0]==2)
        assert count(n)==totals[n]
    print(f'Direct comparison of the digit rule at all {limit+1:,} targets through {limit:,}.')


def initial(limit=1000):
    """All extensions from 0,2 which meet the cap, including above the cutoff."""
    marks=[0,2]
    totals=Counter([0,2,4])
    nodes=0
    survivors=[]
    def enter(n):
        nonlocal nodes
        nodes+=1
        for t in range(n,limit+1,2):
            c=totals[t]
            assert 0<=c<=3
            if c in (0,3):
                continue
            # Adding t creates the distinct targets t+x and 2t.
            # No old target reaches 2t. Verify the entire cap.
            if all(totals[t+x]<3 for x in marks):
                for x in marks:
                    totals[t+x]+=1
                totals[2*t]+=1
                marks.append(t)
                enter(t+2)
                marks.pop()
                totals[2*t]-=1
                for x in marks:
                    totals[t+x]-=1
            if c==1:
                return
        survivors.append(tuple(marks))
    enter(4)
    assert survivors==[tuple(sorted(ternary(limit)))]
    print(f'Initial search through {limit}. {nodes:,} insertion states, unique prefix of {len(survivors[0])} marks.')


def prove_impossible(old,first):
    """Enumerate new bits b_j; require old_j + sum b_i 1_S(2j-2i) in {0,2,3}.

    The bit b_0 is given. A one at index i adds shifted copies of
    the characteristic function of S. No lookahead pruning is needed.
    Return the largest offset tested and the number of recursive calls.
    """
    L=len(old)-1
    offsets=sorted(x//2 for x in ternary(2*L))
    assert min(old)>=0 and old[0]+first in (2,3)
    def shifted(values,i):
        ans=values.copy()
        for x in offsets:
            if i+x>L:
                break
            ans[i+x]+=1
        return ans
    visits=0
    def search(start,values):
        nonlocal visits
        visits+=1
        for j in range(start,L+1):
            c=values[j]
            if c>3:
                return 2*j
            if c in (0,3):
                continue
            branch=search(j+1,shifted(values,j))
            if c==1:
                return branch
            assert c==2
            return max(branch,search(j+1,values))
        raise AssertionError('Surviving branch at end of interval')
    return search(1,shifted(old,0) if first else old),visits


def low():
    Q=729
    L=132
    assert 2*L<Q
    small=ternary(2*L)
    cases=Counter()
    visits=largest=0
    # A compressed high block has at most four trits.
    for h in range(1,3**4):
        if shape(h)[0]>3:
            continue
        for d in range(1,Q):
            v=h*Q+d
            if v%2 or v%243==0:
                continue
            w,c=shape(v)
            drop=w==2 and c==0 and v%3==0
            add=w==4 and c>0
            if not (drop or add):
                continue
            cases['omissions' if drop else 'insertions']+=1
            # In this interval there cannot be two terms at least v.
            old=[count(v+2*j) for j in range(L+1)]
            for i in range(L+1):
                if shape(v+2*i)[0]==2:
                    for x in small:
                        if i+x//2<=L:
                            old[i+x//2]-=1
            assert old[0]==2
            # Independently compute the old multiplicities by counting pairs.
            known=ternary(v-1)
            brute=Counter(x+y for x,y in combinations_with_replacement(known,2))
            assert old==[brute[v+2*j] for j in range(L+1)]
            last,n=prove_impossible(old,int(add))
            visits+=n
            largest=max(last,largest)
    assert sum(cases.values())==306
    print(f'Smallest power below 243. {cases["omissions"]} omissions, {cases["insertions"]} insertions, '
          f'{visits:,} recursive calls, last conflict at offset {largest}.')


def mixed():
    """The five short exceptions and the remaining translated interval."""
    for u in (5,7,19,21,55):
        # x ranges from u through 129. Earlier translated points have
        # coordinates equal to powers below u. The new bit at u is 1.
        s=ternary(129)
        old=[sum(x-y in s for y in powers(u-1)) for x in range(u,130,2)]
        last,n=prove_impossible(old,1)
        print(f'Mixed exception u={u}. {n} recursive calls, last conflict at x={u+last}.')
    ps=set(powers(73))
    old=[2*int(1+z in ps) for z in range(0,73,2)]
    last,n=prove_impossible(old,1)
    print(f'Translated interval. {n} recursive calls, last conflict at z={last}.')


if __name__=='__main__':
    test_formula(3**10)
    initial()
    low()
    mixed()
