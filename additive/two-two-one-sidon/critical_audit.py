"""Check the quotient derivative and moving branch incidence in independent prime fields."""
from collections import Counter
import json


def run(p):
    derivative_tests = 0
    for u in range(1,p):
        for v in range(1,p):
            for y in range(p):
                h = 1-y
                n = u*y*y*(1-v*h*h)
                d = u*y*y-v*h*h
                dn = 2*u*y*(1-v*h*h)+2*u*v*y*y*h
                dd = 2*u*y+2*v*h
                cubic = u*y**3+v*h**3-1
                assert (dn*d-n*dd-2*u*v*y*h*cubic)%p == 0
                derivative_tests += 1
    # For fixed x,r,t away from the boundary, recover A,B uniquely.
    # This tests every rational residual incidence, without using elimination.
    incidences = Counter()
    inverse = [0]+[pow(i,-1,p) for i in range(1,p)]
    for x in range(2,p):
        for r in range(2,p):
            denom_a = x*x*r**3 % p
            denom_b = (1-x)**2*(1-r)**3 % p
            for t in range(2,p):
                a = t*inverse[denom_a] % p
                b = (1-t)*inverse[denom_b] % p
                incidences[a,b,t] += 1
    peak = max(incidences.values())
    assert peak <= 12
    return dict(characteristic=p, derivative_tests=derivative_tests,
                rational_residual_incidences=sum(incidences.values()),
                maximum_over_fixed_A_B_t=peak)


print(json.dumps([run(p) for p in (3,5,7,11,13,19,31,37,41,61)],indent=2))
