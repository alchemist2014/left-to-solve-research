from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
import json


@cache
def support(A):
    assert A==tuple(sorted(set(A))) and A[0]>=0
    D=frozenset(y-x for x,y in combinations(A,2))
    assert 2*len(D)==len(A)*(len(A)-1)
    return D


def admissible(A,D,k,T):
    # Direct test of all new distances against the existing ones,
    # the target, zero and each other.
    used={k}
    for x in (T,T+k):
        for a in A:
            d=abs(x-a)
            if not d or d in D or d in used:
                return False
            used.add(d)
    return True


@cache
def place(A,k):
    D=support(A)
    m=len(A)
    assert k>0 and k not in D
    centers={a-i for a in A for i in (0,k)}
    assert len(centers)==2*m
    forbidden={a+b-c-i for a,b in combinations_with_replacement(A,2)
               for c in A for i in (0,k)}
    assert centers<=forbidden and len(forbidden)<=m*m*(m+1)
    forbidden.update(a+k for a in A)
    forbidden.update(a-2*k for a in A)
    forbidden.update((x+y)//2 for x,y in combinations(centers,2) if (x+y)%2==0)
    bound=m**3+3*m*m+m
    assert len(forbidden)<=bound<(m+1)**3
    T=0
    while T in forbidden:
        assert not admissible(A,D,k,T)
        T+=1
    assert admissible(A,D,k,T)
    assert T<=len(forbidden)<=2*m**3+4*m*m+6*m
    C=tuple(sorted(A+(T,T+k)))
    assert len(C)==m+2 and D<support(C) and k in support(C)
    return C,T


def survey(v,A):
    # Independent cyclic check and actual positive differences after
    # each of the v cuts.
    residues=Counter((a-b)%v for a in A for b in A if a!=b)
    assert residues==Counter(range(1,v))
    cuts=[tuple(sorted((a-c)%v for a in A)) for c in range(v)]
    assert all(len(U)==len(A) and U[-1]<v for U in cuts)
    ground=range(1,v+3)
    lost=[sum(1<<(k-1) for k in ground if k not in support(U)) for U in cuts]
    counts=[sum(k not in support(U) for U in cuts) for k in ground]
    assert counts==[min(k,v) for k in ground]
    rows=Counter()
    transitions=set()
    histogram=Counter()
    worst=None
    for mask in range(1<<len(ground)):
        E=tuple(k for k in ground if mask & (1<<(k-1)))
        total=sum(min(k,v) for k in E)
        missing=[(mask & bits).bit_count() for bits in lost]
        assert sum(missing)==total
        c=missing.index(min(missing))
        h=missing[c]
        assert v*h<=total
        U=cuts[c]
        holes=[k for k in E if k not in support(U)]
        assert h==len(holes)
        C=U
        steps=0
        for k in holes:
            if k in support(C):
                continue
            transitions.add((C,k))
            C,T=place(C,k)
            steps+=1
            rows['max_T']=max(rows['max_T'],T)
        n=len(C)
        assert set(U)<=set(C) and min(C)>=0
        assert n==len(U)+2*steps<=len(A)+2*h<=len(A)+2*len(E)
        assert n<=len(A)+2*(total//v)
        assert v*n<=v*len(A)+2*total<=v*len(A)+2*sum(E)
        assert max(C)<(n-1)**3+max((v-1,)+E)
        # Recount every ordinary ordered positive difference for each
        # final set from scratch, independent of the transition cache.
        reps=Counter(x-y for x in C for y in C if x>y)
        assert len(reps)==n*(n-1)//2 and set(reps.values())=={1}
        assert all(reps[k]==1 for k in E)
        rows['subsets']+=1
        rows['within_modulus']+=int(not E or E[-1]<v)
        rows['cut_subset_pairs']+=v
        rows['best_cut_holes']+=h
        rows['repairs']+=steps
        rows['incidentally_covered']+=h-steps
        rows['target_checks']+=len(E)
        rows['positive_pairs_recounted']+=len(reps)
        rows['max_mark']=max(rows['max_mark'],max(C))
        histogram[n]+=1
        if worst is None or n>len(worst['result']):
            worst=dict(targets=E,cut=c,holes=holes,result=C)
    rows['distinct_transitions']=len(transitions)
    rows['smaller_T_rejected']=sum(place(C,k)[1] for C,k in transitions)
    return dict(v=v,seed=A,missing_counts=counts,checks=rows,
                sizes=dict(sorted(histogram.items())),largest_example=worst)


if __name__=='__main__':
    seeds=[(3,(0,1)),(7,(0,1,3)),(13,(0,1,3,9))]
    print(json.dumps([survey(v,A) for v,A in seeds],indent=2))
