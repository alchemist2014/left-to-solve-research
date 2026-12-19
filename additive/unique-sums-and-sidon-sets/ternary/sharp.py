"""Finite checks of the sharp cutoff theorem, with least positive mark two."""
from collections import Counter
from itertools import combinations_with_replacement as cwr
from check import powers, ternary

if not __debug__:
    raise RuntimeError('Keep assertions enabled.')


def final_offsets():
    # At t=18m+z, 0<=z<=40, old marks contribute 1_S(z);
    # the translated powers contribute 2 if z+1 is a power. The zero
    # offset below represents the old contribution, not an extra mark.
    p=set(powers(41))
    s=ternary(40)
    paths=[(0,)]
    for z in range(2,40,2):
        nxt=[]
        for path in paths:
            def count(u):
                return 2*int(u+1 in p)+sum(u-j in s for j in path)
            assert count(z)<=3
            if count(z)!=1:
                nxt.append(path)
            if (z not in (18,24) and count(z)>0 and
                    all(count(z+j)<3 for j in s if z+j<=40)):
                nxt.append(path+(z,))
        paths=nxt
        if z in (32,34,36,38):
            print(f'Through z={z}, {len(paths)} possible lists, including the formal 0:',paths)
            if z==32:
                assert [a for a in paths if a[-1]==32]==[(0,4,12,22,32)]
            elif z<38:
                assert all(a[-1]<=32 for a in paths)
            else:
                assert not paths


def extremal(k,offsets):
    m=3**k
    s=ternary(16*m-1)
    y={16*m+x-1 for x in powers(m)}
    z={18*m+x for x in offsets}
    marks=sorted(s|y|z)
    assert len(marks)==len(s)+len(y)+len(z)
    assert marks[-1]==18*m+max(offsets)
    counts=Counter(x+y for x,y in cwr(marks,2))
    assert max(counts.values())==3
    assert sorted(n for n in counts if n<=18*m+37 and counts[n]==1)==[0,2]
    assert counts[18*m+38]==1
    assert min(set(marks)^ternary(marks[-1]))==16*m
    return sum(counts.values())


if __name__=='__main__':
    final_offsets()
    pairs=sum(extremal(k,z) for k in range(5,21) for z in ((4,12,22,32),(4,10,16,30)))
    print(f'Checked {pairs:,} pairs across the sharp examples for 5 <= k <= 20.')
