"""Exact Ruzsa row multiplicities and genus-one Gram-curve point counts."""
from itertools import product
from math import isqrt
import json


def check(p, weight):
    # Encode each monic quadratic by (linear coefficient, constant).
    squares = {s*s % p for s in range(1,p)}
    def eta(x):
        return 0 if not x else 1 if x in squares else -1
    models = regular = points_checked = fibers = 0
    for h,d in product(range(1,p),range(p)):
        models += 1
        rows = {}
        for u in range(1,p):
            scaled = weight*u - d
            unit = pow(u, weight, p)
            lin = (-2*scaled-4*h*pow(unit,-1,p)) % p
            con = scaled**2 % p
            disc = (lin*lin-4*con) % p
            assert disc == 16*h*(unit*scaled+h)*pow(unit,-2,p) % p
            counts = []
            for s in range(p):
                count = sum((y*(s-scaled-y)*unit-h*s) % p == 0 for y in range(p))
                assert count == 1+eta((s*s+lin*s+con)%p)
                counts.append(count)
                fibers += 1
            if disc:
                rows[u] = (lin,con,counts)
            regular += bool(disc)
        assert p-1-len(rows)<=weight+1
        for u,(lin,con,counts) in rows.items():
            bad = 0
            for v,(li,co,other) in rows.items():
                if lin == li:
                    intersects = con == co
                else:
                    common = (co-con)*pow(lin-li,-1,p) % p
                    intersects = (common*common+lin*common+con) % p == 0
                if intersects:
                    bad += 1
                    continue
                # Four rational places at infinity on smooth fiber product.
                rational_points = 4+sum(x*y for x,y in zip(counts,other))
                assert abs(rational_points-p-1)<=isqrt(4*p)
                points_checked += 1
            assert bad <= 2*(weight+2)
    return dict(prime=p, weight=weight, models=models, regular_rows=regular,
                quadratic_fibers=fibers, genus_one_hasse_checks=points_checked)


if __name__ == '__main__':
    print(json.dumps([check(p, weight) for p in (5,7,11,13,17,19) for weight in (1,2,3,4,5) if weight<p],indent=2))
