"""Exact pole separation, deleted sites and zero-difference exceptions."""
from itertools import product
import json


def check(p, weight):
    tested = degenerate = same_poles = zeros = kernels = 0
    for h,d in product(range(1,p),range(p)):
        regular = {}
        bad = 0
        kernels += 1
        for u in range(1,p):
            pole = pow(h*pow(u,weight,p),-1,p)
            zero = (-weight*u-d) % p
            if pole == zero:
                bad += 1
                zeros += int((h*pow(u,weight,p)*pole-1)%p == 0)
            else:
                assert (pole+weight*u+d)%p
                regular[u] = pole
        assert bad <= weight+1
        degenerate += bad
        for u,pole in regular.items():
            partners = 0
            for t,other in regular.items():
                if other == pole:
                    same_poles += 1
                    partners += 1
                else:
                    assert pow(u,weight,p) != pow(t,weight,p)
                tested += 1
            assert partners <= weight
    return dict(prime=p,weight=weight,kernels=kernels,regular_row_pairs=tested,
                coinciding_pole_partners=same_poles,degenerate_rows=degenerate,zero_fibers=zeros)


if __name__ == '__main__':
    print(json.dumps([check(p,l) for p in (5,7,11,13,17,19,23,29,31)
                      for l in (1,2,3,4,5) if l<p],indent=2))
