"""Enumerate ordinary solution-free subsets and check even-field affine reparametrization."""
from itertools import product
from math import gcd
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from line_model import get_line
from toric_field import Field


def count_subsets(supports, k):
    independent = [True]*(1<<k)
    for edge in supports:
        free = ((1<<k)-1) ^ edge
        subset = free
        while True:
            independent[edge|subset] = False
            if not subset:
                break
            subset = (subset-1)&free
    return sum(independent), max(mask.bit_count() for mask,valid in enumerate(independent) if valid)


def run(p, e, family):
    q = p**e
    field = Field(p,e*(2 if family=='bose' else 3))
    v,raw,coords,_,_ = get_line(field,q,family)
    original = list(coords.values()) if family=='bose' else raw
    k = len(original)
    records = []
    modular = 0
    units = [i for i in range(1,v) if gcd(i,v)==1]
    # Full small affine census; larger test fields use specified parameter samples.
    shifts = range(v) if q<=7 else (0,1,v//2,v-1)
    if q>7:
        units = sorted({units[0],units[1],units[-1]})
    for a,b in product(units,shifts):
        marks = sorted(1+(a*d+b-1)%v for d in original)
        lookup = {mark:i for i,mark in enumerate(marks)}
        all_edges, distinct = set(), set()
        upper = sum(1<<i for i,t in enumerate(marks) if 5*t>v)
        if p==2:
            translated = {(u+b)%v for u in marks}
            assert translated == {2*u%v for u in marks}
        for i,j,h in product(range(k),repeat=3):
            x,y,z = marks[i],marks[j],marks[h]
            total = 2*x+2*y+z
            if p==2:
                w = 1+(total-1)%v
                assert (w in lookup) == (((2*x%v)+(2*y%v)+(z+b)%v)%v in translated)
                modular += 1
            if total not in lookup:
                continue
            ids = {i,j,h,lookup[total]}
            edge = sum(1<<slot for slot in ids)
            assert (edge&upper) != edge
            all_edges.add(edge)
            if len(ids)==4:
                distinct.add(edge)
        ca,ma = count_subsets(all_edges,k)
        cd,md = count_subsets(distinct,k)
        assert upper.bit_count()<=ma<=md and ca<=cd
        records.append((ma,md,ca,cd))
    return dict(q=q,family=family,marks=k,affine_pairs=len(records),
                all_subsets_tested_per_convention=len(records)*(1<<k),
                maxima_all=[min(x[0] for x in records),max(x[0] for x in records)],
                maxima_distinct=[min(x[1] for x in records),max(x[1] for x in records)],
                frobenius_triples_checked=modular)


print(json.dumps([run(p,e,family) for family in ('bose','singer')
                  for p,e in [(2,1),(3,1),(2,2),(5,1),(7,1),(2,3),(3,2)]],indent=2))
