"""Exhaustive small grids for the descent and layer steps at orders 2,3,4."""
from collections import Counter
from itertools import combinations_with_replacement, product
import json


def vector_sum(points):
    return tuple(map(sum,zip(*points)))


def run(h):
    grid=list(product(range(3),range(3)))
    tests=Counter()
    for mask in range(1,1<<len(grid)):
        points=[p for i,p in enumerate(grid) if mask>>i&1]
        by={}
        for t in combinations_with_replacement(points,h):
            by.setdefault(vector_sum(t),[]).append(t)
        tests['sets']+=1
        for swapped in (False,True):
            height=lambda v: v[int(swapped)]
            along=lambda v: v[int(not swapped)]
            m=min(map(height,points))
            f=max((p for p in points if height(p)==m),key=along)
            for b in points:
                if height(b)==m:continue
                t=tuple(sorted([f]*(h-1)+[b]))
                other=[c for c in by[vector_sum(t)] if c!=t]
                tests['layer_inputs']+=1
                for c in other:
                    layer=[p for p in c if height(p)>m]
                    if len(layer)==1:
                        assert height(layer[0])==height(b) and along(layer[0])>along(b)
                        tests['forward_alternatives']+=1
                    else:
                        assert len(layer)>=2 and max(map(height,layer))<height(b)
                        tests['lower_layer_alternatives']+=1
            a=min(points,key=lambda v:4*height(v)+along(v))
            score=lambda p:4*height(p)+along(p)
            for b in points:
                t=tuple(sorted([a]*(h-1)+[b]))
                for c in by[vector_sum(t)]:
                    if c!=t:
                        assert all(score(p)<score(b) for p in c)
                        tests['descent_alternatives']+=1
    return dict(tests)

if __name__=='__main__':
    print(json.dumps({h:run(h) for h in (2,3,4)},indent=2))
