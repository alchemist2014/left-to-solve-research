"""Deletion witnesses and exhaustive folded subparents of a cyclic (31,6,1) design."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from fractions import Fraction
import json


def pairs(a):
    return combinations_with_replacement(a, 2)


def main():
    deletions = folds = projected = 0
    for mask in range(1,1 << 13):
        marks = [i for i in range(13) if mask & (1 << i)]
        kept_sum = set()
        removed = set()
        deficit = 0
        for x,y in pairs(marks):
            if x+y in kept_sum:
                removed.add(y)
                deficit += 1
            kept_sum.add(x+y)
        subset = sorted(set(marks)-removed)
        assert len(removed) <= deficit
        assert len({x+y for x,y in pairs(subset)}) == len(subset)*(len(subset)+1)//2
        deletions += 1
    # Independent combinatorial search for a parent (no input from field arithmetic).
    v = 31
    parent = next((0,1)+rest for rest in combinations(range(2,v),4)
                  if len({(a-b)%v for a in (0,1)+rest for b in (0,1)+rest}) == v)
    for move in range(v):
        original = tuple(sorted((x+move)%v for x in parent))
        for r in range(2,7):
            for b in combinations(original,r):
                for ell in (2,3,4,5):
                    C = (3*v//ell+1)*ell
                    folded = sorted([x+ell for x in b]+[C-x+ell for x in b])
                    counts = Counter(x+y for x,y in pairs(folded))
                    assert sorted(counts.values()) == [1]*(2*r*r)+[r]
                    assert counts[C+2*ell] == r
                    f = Counter(x%ell for x in folded)
                    bcounts = Counter(x%ell for x in b)
                    assert all(f[j] == bcounts[j]+bcounts[(-j)%ell] for j in range(ell))
                    residues = Counter(s%ell for s in counts)
                    conv = Counter()
                    for j,w in f.items():
                        for i,u in f.items():
                            conv[(j+i)%ell] += w*u
                    n = 2*r
                    tv = sum(abs(Fraction(residues[j],len(counts))-Fraction(conv[j],n*n))
                             for j in range(ell))/2
                    assert tv <= Fraction(r-1,n*(n+1)//2)+Fraction(n-1,n*(n+1))
                    projected += 1
                folds += 1
    print(json.dumps(dict(deletion_witness_sets=deletions,cyclic_parent=parent,
                          projected_folds=projected,thinned_cut_subparents=folds),indent=2))


if __name__ == '__main__':
    main()
