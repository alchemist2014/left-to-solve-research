"""Finite binary counting identities and the modulo-four block argument."""
from itertools import combinations, combinations_with_replacement
from collections import Counter

if not __debug__:
    raise RuntimeError("Run without Python optimization.")


def binary(r):
    # For two distinct summands sharing one target, check the two
    # orientations. The diagonal contributes only one ordered term.
    # Distinct summands can have equal labels, checked separately below.
    sz=1<<r
    masks=range(sz)
    pairs=0
    identities=0
    for I in range(1,sz):
        j=I&-I
        parts=[J for J in masks if J&j and J&I==J]
        # Each entry lists v for which the indicator (v & J) == J
        # is one. Bit i of a Python integer records the i-th label.
        meet=[sum(1<<v for v in masks if v&J==J) for J in masks]
        for u in masks:
            both=0
            for J in parts:
                if u&J==J:
                    both ^= meet[I^J]
                if u&(I^J)==I^J:
                    both ^= meet[J]
            wanted=sum(1<<v for v in masks if (u^v)&I==I)
            assert both==wanted
            diag=sum(1 for J in parts if u&J==J and u&(I^J)==I^J)
            # In the singleton equation the Frobenius square is extra.
            assert (diag + (I==j and bool(u&I)))%2==0
        identities+=sz*(sz+1)//2
    pairs+=sz*(sz+1)//2
    # M^2 cancellation over the group, accounting for indeterminates.
    for shift in masks:
        c=Counter(tuple(sorted([v,v^shift])) for v in masks)
        assert all(k==(2 if shift else 1) for k in c.values())
    return pairs,identities


def blocks():
    total=0
    for n in range(1,15):
        for mask in range(1,1<<n):
            a=[j for j in range(n) if mask>>j&1]
            gap=min((x-y for y,x in zip(a,a[1:])),default=n+1)
            for delta in range(1,min(gap,n+1)):
                total+=1
                h=a+[x+delta for x in a]
                assert len(set(h))==len(h)
                sums=Counter(x+y for x,y in combinations_with_replacement(a,2))
                all_sums=Counter(x+y for x,y in combinations_with_replacement(h,2))
                for s,num in sums.items():
                    # Distinct blocks yield two shifts. A diagonal yields one.
                    assert all_sums[s+delta]>=2*num-(s%2==0 and s//2 in a)
    return total


if __name__=="__main__":
    rows=[binary(d) for d in range(1,9)]
    print("Binary identities through dimension 8, including diagonals.",
          sum(x for x,_ in rows),"unordered label pairs,",
          sum(y for _,y in rows),"pair and index-set instances.")
    print(blocks(),"separated minima and shift configurations through length 14.")
