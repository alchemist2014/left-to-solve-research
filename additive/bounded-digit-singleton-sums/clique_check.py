"""Exact two-slot label tests for the infinite subset theorem, with integer offsets."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import json


def matching_counts(E, labels):
    x,y,z,w = labels
    counts = Counter()
    for edge1,edge2 in [((x,y),(z,w)), ((x,z),(y,w)), ((x,w),(y,z))]:
        for a,b in product(E[edge1], E[edge2]):
            counts[a+b] += 1
    return counts


def four_slots(letters, max_offset):
    entries = list(product(letters, repeat=2))
    masks = [tuple(r for r in range(max_offset+1) if m >> r & 1)
             for m in range(1 << (max_offset+1))]
    cap_ok = asymmetric = symmetric = checks = 0
    for table in product(masks, repeat=len(entries)):
        E = dict(zip(entries, table))
        if any(max(matching_counts(E, q).values(), default=0)>2
               for q in product(letters, repeat=4)):
            continue
        cap_ok += 1
        assert all(not E[x,x] for x in letters)
        assert all(len(offsets)<=1 for offsets in E.values())
        orientations = [(x,y,r) for x,y in entries for r in E[x,y] if r not in E[y,x]]
        if orientations:
            asymmetric += 1
            for x,y,r in orientations:
                assert matching_counts(E, (x,y,x,y))[2*r] == 1
                checks += 1
        else:
            symmetric += 1
    return dict(letters=len(letters), max_offset=max_offset, tables=len(masks)**len(entries),
                cap_two=cap_ok, asymmetric=asymmetric, symmetric=symmetric,
                checked_oriented_witnesses=checks)


def symmetric_centers():
    # Build literal integer-vector marks on five independent slots. The
    # catalogs include every combination of the four optional one-slot marks.
    letters = (1,2)
    nslots = 5
    models = pairs = capped_pairs = unequal_cap = 0
    for r,mask,constant_mask in product(range(2),range(16),range(4)):
        marks=set()
        def place(off, items):
            v = [0]*(nslots+1)
            v[0]=off
            for i,x in items:v[i+1]=x
            return tuple(v)
        for t in range(2):
            if constant_mask >> t & 1:marks.add(place(t,[]))
        for i in range(nslots):
            for x,t in product(letters,range(2)):
                if mask >> (2*(x-1)+t) & 1:marks.add(place(t,[(i,x)]))
        for i,j in combinations(range(nslots),2):
            for x,y in [(1,2),(2,1)]:marks.add(place(r,[(i,x),(j,y)]))
        counts = Counter(tuple(a+b for a,b in zip(X,Y))
                         for X,Y in combinations_with_replacement(sorted(marks),2))
        models += 1
        for a,b in [(1,2),(2,1)]:
            family = [place(r,[(0,a),(j,b)]) for j in range(1,nslots)]
            for X,Y in combinations(family,2):
                k = counts[tuple(x+y for x,y in zip(X,Y))]
                assert k%2 == 1
                pairs += 1
                if k<=2:
                    assert k==1
                    capped_pairs+=1
                else:unequal_cap+=1
    return dict(models=models, tested_pairs=pairs, within_cap=capped_pairs, above_cap=unequal_cap)


def boundary_examples():
    powers={0} | {1<<k for k in range(13)}
    counts=Counter(x+y for x,y in combinations_with_replacement(sorted(powers),2))
    assert max(counts.values())==2 and all(counts[2*(1<<k)]==2 for k in range(12))
    grid={(4**(2*i)+4**(2*j+1)) for i,j in product(range(7), repeat=2)}
    diagonal=[4**(2*i)+4**(2*i+1) for i in range(7)]
    counts=Counter(x+y for x,y in combinations_with_replacement(sorted(grid),2))
    assert max(counts.values())==2 and all(counts[x+y]==2 for x,y in combinations(diagonal,2))
    return dict(checked_nonunique_doubles=12, grid_side=7, nonunique_cross_sums=21)


if __name__=='__main__':
    print(json.dumps(dict(four_slots=[four_slots(range(2),2),four_slots(range(3),0)],
                          symmetric=symmetric_centers(), boundaries=boundary_examples()),indent=2))
