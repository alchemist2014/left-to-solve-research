"""Check a one-long-factor even-mass criterion against unrestricted character enumeration."""
from itertools import product
from functools import lru_cache
from pathlib import Path
import importlib.util
import json

source=Path(__file__).resolve().with_name('general_phases.py')
spec=importlib.util.spec_from_file_location('old',source)
old=importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)


def walsh(signs):
    v=list(signs)
    step=1
    while step<len(v):
        for j in range(0,len(v),step*2):
            for k in range(step):
                x,y=v[j+k],v[j+k+step]
                v[j+k],v[j+k+step]=x+y,x-y
        step*=2
    return tuple(v)


@lru_cache(None)
def spectra(b):
    return [walsh((1,)+s) for s in product((-1,1),repeat=(1<<b)-1)]


def count(v,b,t,rad):
    M=1<<b
    n=M<<v
    e=1<<v
    root=(t**(e//2))*(2**(e//4) if rad else 1)
    if root%n:
        return (1<<v if rad and v==3 and not b and t%2 else 0)
    ws=spectra(b)
    total=(1<<v)*(1<<(2*M-2))
    if not rad:
        for j in range(2,v+1):
            m_j=t**(e//(1<<j))
            total*=sum(all((x*m_j*(1<<(j-1)))%n==0 for x in w) for w in ws)
        return total
    if v==3:
        for power in (1,2):
            total*=sum(all(x*t**power%(2*M)==0 for x in w) for w in ws)
        return total
    for j in range(2,v-2):
        l=e//(1<<j)
        c=t**l*2**(l//2)*(1<<(j-1))
        total*=sum(all((c*x)%n==0 for x in w) for w in ws)
    # Matching residues make the test count factor across all three sign blocks.
    from collections import Counter
    parts=[]
    for power in (4,2,1):
        hist=Counter(tuple((t**power*x)%(2*M) for x in w)
                     for w in ws if all((t**power*x)%M==0 for x in w))
        parts.append(hist)
    return total*sum(val*parts[1][a]*parts[2][a] for a,val in parts[0].items())


def compare(v,b,t,rad):
    ms=[1<<v]+[2]*b
    xs,_,add=old.tables(ms)
    rows=old.groups_of_characters(ms,xs)
    raw=ok=0
    for phases in old.phases(ms,rad,rows):
        f=old.profiles(ms,t,rad,phases,rows,xs)
        raw+=1
        if f is not None:
            assert old.constant(f,add)
            ok+=1
    pred=count(v,b,t,rad)
    assert ok==pred,(v,b,t,rad,ok,pred)
    return (v,b,t,rad,raw,ok)


def arithmetic_formula(b):
    # For b>=3, 8-divisible spectra characterize extended Hamming code
    # words of weight divisible by four.
    M=1<<b
    return ((1<<(M-b-2))+(1<<(M//2-1)))


if __name__=='__main__':
    rows=[]
    for v,b in [(2,0),(2,1),(2,2),(3,0),(3,1),(4,0),(4,1),(5,1)]:
        for t in [1,2,3,4]:
            for rad in [False,True] if v>=3 else [False]:
                if not rad and t%2:continue
                rows.append(compare(v,b,t,rad))
    for b in (3,4):
        assert 2*sum(all(x%8==0 for x in w) for w in spectra(b))==arithmetic_formula(b)
    print(json.dumps(dict(columns=['v','b','r','sqrt_two','phase_lists','valid_profiles'],
        direct_general_scan=rows,rank_six_mod8_walsh_count=arithmetic_formula(6)),indent=2))
