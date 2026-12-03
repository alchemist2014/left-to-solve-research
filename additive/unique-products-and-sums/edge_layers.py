"""Finite checks for the exposed-edge reduction. All coordinates and tests are exact."""
from collections import defaultdict
from itertools import combinations_with_replacement, product
import json


def plus(a, b):
    return a[0]+b[0], a[1]+b[1]


def scalar(a, b):
    return a[0]*b[0]+a[1]*b[1]


def examine(points, totals):
    fibers = defaultdict(list)
    for a,b in combinations_with_replacement(points, 2):
        fibers[plus(a,b)].append((a,b))
    # Generic normals listed here are injective on the whole bounding box.
    for ux,uy in ((1,5),(5,1),(-5,1),(-1,5),(1,-5),(5,-1),(-1,-5),(-5,-1)):
        order = {p:ux*p[0]+uy*p[1] for p in points}
        anchor = min(points, key=order.get)
        assert len(fibers[plus(anchor, anchor)]) == 1
        for a in points:
            pairs = fibers[plus(anchor,a)]
            if len(pairs)>1:
                assert any(order[b]<order[a] and order[c]<order[a] for b,c in pairs)
            totals["anchor_mark_pairs"] += 1
    for normal in ((0,1),(1,0),(1,1),(1,-1),(-2,1),(1,2)):
        along = (normal[1],-normal[0])
        base = min(scalar(p,normal) for p in points)
        slices = defaultdict(list)
        for p in points:
            slices[scalar(p,normal)-base].append(p)
        root = max(slices[0],key=lambda p:scalar(p,along))
        for layer, marks in slices.items():
            if not layer:
                continue
            for b in marks:
                pairs = fibers[plus(root,b)]
                outside = any(scalar(s,normal)>base and scalar(t,normal)>base
                              for s,t in pairs)
                if len(pairs)>1 and not outside:
                    options = [t for s in slices[0] for t in marks
                               if plus(s,t)==plus(root,b) and scalar(t,along)>scalar(b,along)]
                    assert options
                    totals["forced_forward_steps"] += 1
            biggest = max(marks,key=lambda p:scalar(p,along))
            pairs = fibers[plus(root,biggest)]
            assert len(pairs)==1 or any(scalar(s,normal)>base and scalar(t,normal)>base
                                        for s,t in pairs)
            totals["layer_maxima"] += 1
    totals["sets"] += 1
    totals["cap_two_sets"] += max(map(len,fibers.values()))<=2


box = list(product(range(3),range(4)))
counts = defaultdict(int)
for mask in range(1,1<<len(box)):
    examine([p for i,p in enumerate(box) if mask & (1<<i)], counts)
print(json.dumps(dict(box=[3,4], counts=dict(counts)),indent=2,sort_keys=True))
