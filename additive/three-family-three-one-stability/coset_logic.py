"""Direct finite referee tests of the exact conditional-zero implication."""
import itertools
import json


def bounded_sum(size, total):
    if not size:
        if not total:
            yield ()
        return
    for x in range(max(0,total-3*(size-1)),min(3,total)+1):
        for tail in bounded_sum(size-1,total-x):
            yield (x,)+tail


def test(moduli):
    elems=list(itertools.product(*(range(d) for d in moduli)))
    index={x:i for i,x in enumerate(elems)}
    n=len(elems)
    differences=[[index[tuple((x-y)%d for x,y,d in zip(a,b,moduli))] for b in elems] for a in elems]
    good=0
    clauses=0
    for f in bounded_sum(n,n): # F=f/3 has mean 1/3
        support=[i for i in range(n) if f[i]]
        for c in range(n):
            clauses+=1
            if not all(f[differences[differences[c][s]][t]]==3 for s in support for t in support):
                continue
            S=set(support)
            assert set(f)=={0,3}
            H={differences[s][support[0]] for s in support}
            assert len(H)*3==n and c in H
            assert all(differences[s][t] in H for s,t in itertools.product(H,repeat=2))
            good+=1
    return dict(moduli=moduli,tests=clauses,zero_defect=good)


rows=[test((n,)) for n in (2,3,4,5,6,7,8,9)]+[test((3,3))]
four=[]
for c in range(3):
    for missing in range(3):
        for output_missing in range(3):
            kept=sum(i!=missing and j!=missing and (c-i-j)%3!=missing and s!=output_missing
                     for i,j,s in itertools.product(range(3), repeat=3))
            assert kept>=4 and (c or kept==4)
            four.append(kept)
print(json.dumps(dict(groups=rows,class_tests=len(four),min_retained=min(four),max_retained=max(four)),indent=2))
