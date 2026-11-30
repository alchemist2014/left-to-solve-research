"""Necessary coefficients for universal sums of two squares, one cube and one fourth power."""
from collections import Counter
from functools import cache
from pathlib import Path
import re

@cache
def truant(terms):
    for bound in (128,1024,8192,65536,262144):
        mask=(1<<(bound+1))-1
        data=1
        for coeff,degree in terms:
            new=0
            v=0
            while coeff*v**degree<=bound:
                new |= data<<(coeff*v**degree)
                v+=1
            data=new & mask
        missing=mask ^ data
        if missing:return (missing & -missing).bit_length()-1
    return None


def run():
    source=(Path(__file__).parent/'sources/A272979.seq').read_text()
    line=next(x for x in source.splitlines() if '49 quadruples' in x)
    listed={tuple(map(int,m)) for m in re.findall(r'\((\d+),(\d+),(\d+),(\d+)\)',line)}
    assert len(listed)==49
    found=set()
    levels=Counter()
    max_truant=Counter()
    max_full=0
    def extend(terms,remaining):
        nonlocal max_full
        levels[len(terms)]+=1
        gap=truant(terms)
        if gap is not None:max_truant[len(terms)]=max(max_truant[len(terms)],gap)
        if not remaining:
            sq=sorted(c for c,e in terms if e==2)
            coeffs=(*sq,next(c for c,e in terms if e==3),next(c for c,e in terms if e==4))
            if gap is None:found.add(coeffs)
            else:max_full=max(max_full,gap)
            return
        assert gap is not None, (terms,remaining)
        low=terms[-1][0] if terms else 1
        for coeff in range(low,gap+1):
            for degree in sorted(set(remaining)):
                item=(coeff,degree)
                if terms and item<terms[-1]:
                    continue
                rest=list(remaining)
                rest.remove(degree)
                extend(terms+(item,),tuple(rest))
    extend((),(2,2,3,4))
    print('levels',dict(levels),'max first misses',dict(max_truant))
    print('survivors',len(found),'largest full truant',max_full,'extra',sorted(found-listed),'absent',sorted(listed-found))
    assert found==listed
if __name__=='__main__':run()
