from collections import Counter
from itertools import count
from pathlib import Path
from escalation import truant
import re


def candidates(degrees, fixed=()):
    levels=Counter()
    survivors=[]
    maxgap=0
    def step(chosen,left):
        nonlocal maxgap
        levels[len(chosen)]+=1
        gap=truant(tuple(sorted(fixed+chosen)))
        if not left:
            if gap is None:survivors.append(chosen)
            else:maxgap=max(maxgap,gap)
            return
        if gap is None:
            raise RuntimeError((chosen,left))
        low=chosen[-1][0] if chosen else 1
        for k in range(low,gap+1):
            for d in sorted(set(left)):
                item=(k,d)
                if chosen and item<chosen[-1]:continue
                rest=list(left);rest.remove(d)
                step(chosen+(item,),tuple(rest))
    step((),degrees)
    return survivors,dict(levels),maxgap

def go():
    path=Path(__file__).parent
    s=(path/'sources/A262857.seq').read_text()
    listed={tuple(map(int,m)) for line in s.splitlines() if line.startswith('%C') for m in re.findall(r'\((\d+),(\d+),(\d+),(\d+)\)',line)}
    results,levels,gap=candidates((3,3,2,2))
    found={tuple(k for degree in (3,2) for k,d in t if d==degree) for t in results}
    print('A262857 levels',levels,'largest excluded first miss',gap,'survivors',len(found),'extra',len(found-listed),sorted(found-listed),'missing',sorted(listed-found))
    results,levels,gap=candidates((2,2,2),((1,4),))
    print('A270969 levels',levels,'largest excluded first miss',gap,'survivors',len(results),sorted(tuple(k for k,d in t) for t in results))
if __name__=='__main__':go()
