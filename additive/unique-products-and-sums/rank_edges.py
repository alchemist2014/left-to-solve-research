"""Test overlapping anchors, separated anchors, and disjoint projected fibers."""
from collections import Counter
from itertools import combinations_with_replacement, product
import json


def sums(points, h):
    return Counter(tuple(map(sum, zip(*parts))) for parts in combinations_with_replacement(points, h))


def run(notch, h, cutoff=3):
    # Truncate (conv((0,notch),(notch,0))+orthant) times [0,1].
    points = [p for p in product(range(cutoff+1), range(cutoff+1), range(2))
              if sum(p[:2]) >= notch]
    ambient = sums(points, h)
    certificate = set()
    rays = []
    bounded = []
    vertices = {(0, notch, z) for z in range(2)} | {(notch, 0, z) for z in range(2)}
    for v in vertices:
        certificate.add(tuple(h*k for k in v))
    for z in range(2):
        rays.extend([[(x,0,z) for x in range(notch,cutoff+1)],
                     [(0,y,z) for y in range(notch,cutoff+1)]])
        if notch:
            bounded.append([(notch,0,z),(0,notch,z)])
    for x,y in {point[:2] for point in vertices}:
        bounded.append([(x,y,0),(x,y,1)])
    nonvertex = []
    for ray in rays:
        c = sums(ray,h)
        assert all(ambient[x] == i for x,i in c.items())
        anchor = tuple(h*x for x in ray[0])
        nonvertex.append({k for k,i in c.items() if i == 1 and k != anchor})
    for line in bounded:
        a,b=line
        c=sums(line,h)
        assert all(ambient[x] == i for x,i in c.items())
        ends={tuple(h*k for k in p) for p in line}
        interior={k for k,i in c.items() if i == 1 and k not in ends}
        assert len(interior)>=1+(h>=3)
        nonvertex.append(interior)
    for inside in nonvertex:
        assert not inside & certificate
        certificate.update(inside)
    assert all(ambient[k] == 1 for k in certificate)
    return dict(vertices=len(vertices), unbounded_edges=len(rays), bounded_edges=len(bounded),
                certified_distinct_finite_singleton_values=len(certificate))

print(json.dumps({f"notch_{n}_order_{h}":run(n,h) for n in (0,1) for h in (2,3)},indent=2))
