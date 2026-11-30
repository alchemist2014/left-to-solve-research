"""Independent check of the normalized coefficient classification by two pair-sum tables."""
from functools import cache
from itertools import product, combinations_with_replacement, count
from pathlib import Path
import re


@cache
def pair_sums(a,b,d,e,bound):
    def powers(coeff,degree):
        for x in count():
            value=coeff*x**degree
            if value>bound:return
            yield value
    return {x+y for x in powers(a,d) for y in powers(b,e) if x+y<=bound}


def misses(a,b,c,d,bound):
    left = pair_sums(a,b,2,2,bound)
    right = pair_sums(c,d,3,4,bound)
    return next((n for n in range(bound+1) if not any(n-v in left for v in right if v<=n)),None)

def main():
    source=(Path(__file__).parent/'sources/A272979.seq').read_text()
    line=next(x for x in source.splitlines() if '49 quadruples' in x)
    listed={tuple(map(int,m)) for m in re.findall(r'\((\d+),(\d+),(\d+),(\d+)\)',line)}
    candidates=[]
    for (a,b),(c,d) in product(combinations_with_replacement(range(1,17),2),product(range(1,17),repeat=2)):
        if misses(a,b,c,d,15) is None:
            assert max(a,b,c,d)<16
            candidates.append((a,b,c,d))
    final=set()
    max_missing=0
    last=[]
    for v in candidates:
        missing=misses(*v,824)
        if missing is None:final.add(v)
        elif missing>=max_missing:
            if missing>max_missing:last=[]
            max_missing=missing
            last.append(v)
    assert final==listed and max_missing==824
    print('Independent capped grid:',136*256,'normalized quadruples;',len(candidates),'survive through 15;',len(final),'through 824; last new exclusion',last)
if __name__=='__main__':main()
