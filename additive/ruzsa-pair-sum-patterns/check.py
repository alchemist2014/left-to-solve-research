"""Independent CRT-root, ordinary carry and word checks. Python standard library."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import gcd
import json


def generator(p):
    return next(g for g in range(2,p) if len({pow(g,j,p) for j in range(p-1)})==p-1)


def test_prime(p):
    v=p*(p-1)
    g=generator(p)
    log={pow(g,i,p):i for i in range(p-1)}
    crt={(pow(g,t,p),t%p):t for t in range(v)}
    point={z:crt[z,z] for z in range(1,p)}
    roots=defaultdict(list)
    # Direct algebra, independent of enumerating sums of indices.
    for x in range(1,p):
        for y in range(p):
            roots[crt[x,y]]=[z for z in range(1,p) if (z*z-y*z+x)%p==0]
    assert sum(map(len,roots.values()))==(p-1)**2
    assert sum(len(s)==1 for s in roots.values())==p-1
    assert sum(bool(s) for s in roots.values())==v//2
    # Derive geometric forbidden X values using elimination, without roots.
    geometric_checks=geometric_hits=0
    shifts=range(1,v) if p<=17 else (1,p-1,p,p+1)
    for shift in shifts:
        a,b=pow(g,shift,p),shift%p
        bad=[]
        for x in range(1,p):
            # Res_Y(Y^2-4X,(Y+b)^2-4aX)=((b^2+4(1-a)X)^2-16b²X)
            expression=((b*b+4*(1-a)*x)**2-16*b*b*x)%p
            if expression==0:
                bad.append(x)
        assert len(bad)<=2
        geometric_checks+=1
        geometric_hits+=len(bad)
    units=[a for a in range(1,v) if gcd(a,v)==1]
    cuts=range(v)
    if p>7:
        units=sorted({1,units[len(units)//3],v-1})
        cuts=sorted({0,1,v//2,v-1})
    affine_count=direct_carry_tests=word_starts=gap_tests=0
    example=None
    for a,b in product(units,cuts):
        actual_marks={z:(a*t+b-1)%v+1 for z,t in point.items()}
        sums=Counter(s+t for s,t in combinations_with_replacement(actual_marks.values(),2))
        assert len(sums)==v//2 and max(sums.values())==1
        inv=pow(a,-1,v)
        direct_words={}
        for s in range(1,v+1):
            fiber=roots[(inv*(s-2*b))%v]
            for z in fiber:
                assert (s in sums)==(actual_marks[z]<s)
                assert (s+v in sums)==(actual_marks[z]>=s)
                direct_carry_tests+=2
            assert (s in sums) or (s+v in sums) if fiber else s not in sums and s+v not in sums
            direct_words[s]=bool(fiber) and actual_marks[fiber[0]]<s
            direct_words[s+v]=bool(fiber) and actual_marks[fiber[0]]>=s
        keys=sorted(sums)
        gap=Counter(y-x for x,y in zip(keys,keys[1:]))
        runs=Counter()
        start=prev=keys[0]
        for y in keys[1:]:
            if y!=prev+1:
                runs[prev-start+1]+=1
                start=y
            prev=y
        runs[prev-start+1]+=1
        for m in range(1,min(6,v)):
            histogram=Counter(tuple(direct_words[x+j] for j in range(m)) for x in range(1,2*v-m+2))
            assert sum(histogram.values())==2*v-m+1
            if m>=2:
                assert histogram[(True,)+(False,)*(m-2)+(True,)]==gap[m-1]
                gap_tests+=1
            if m>=3:
                endpoint_runs=((keys[0]==1 and all(z in sums for z in range(1,m-1)) and m-1 not in sums)
                    +(keys[-1]==2*v and all(2*v-z in sums for z in range(m-2)) and 2*v-m+2 not in sums))
                assert histogram[(False,)+(True,)*(m-2)+(False,)]+endpoint_runs==runs[m-2]
            word_starts+=sum(histogram.values())
        if a==1 and b==0:
            example=dict(occupied=len(sums),isolated=runs[1],blocks=sum(runs.values()),gap_counts=dict(sorted(gap.items())))
        affine_count+=1
    return dict(prime=p,cyclic_modulus=v,ordered_seed_pairs=(p-1)**2,affine_lifts=affine_count,
                branch_shift_checks=geometric_checks,branch_shift_exception_values=geometric_hits,
                ordered_endpoint_carry_checks=direct_carry_tests,word_starts=word_starts,
                exact_gap_word_checks=gap_tests,identity_cut=example)


if __name__=='__main__':
    print(json.dumps([test_prime(p) for p in (3,5,7,11,13,17,19,23,29,31)],indent=2))
