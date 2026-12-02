"""Independently check the five-hole estimates using exact companion-matrix traces."""
from collections import Counter
from fractions import Fraction
from math import factorial
import json


def energy(a, b, e, f, j, d):
    degree = 2*b
    # C acts on z^i eta^k in the quotient by the endpoint polynomial and eta^d-1.
    # Trace over the z-basis with coefficients in the cyclic group ring.
    terms = [(a+b,e-f),(b,-f),(b-a,-e-f),(0,-2*f)]
    result = Counter()
    for start in range(degree):
        state = {(start,0):1}
        for _ in range(j):
            next_step = Counter()
            for (i,k),coefficient in state.items():
                if i+1 < degree:
                    next_step[i+1,k] += coefficient
                else:
                    for power,twist in terms:
                        next_step[power,(k+twist)%d] -= coefficient
            state = next_step
        for (i,k),coefficient in state.items():
            if i == start:
                result[k] += coefficient
    return sum(v*v for v in result.values())


def main():
    rows = []
    for a,b,e,f,j in [(1,2,0,1,5),(1,3,0,1,7),(3,4,-1,-1,7)]:
        for d in range(3,32,2):
            value = energy(a,b,e,f,j,d)
            assert value > (2*b+1)**2
            rows.append([a,b,j,d,value])
    assert sum(Fraction(161,100)**i/factorial(i) for i in range(11)) > 5
    log2_lower = Fraction(2,3)
    sparse_exponent = Fraction(785,1000)*25*Fraction(161,100)
    assert 1+sparse_exponent/log2_lower < 49
    assert Fraction(301,2**12)+Fraction(1,2**20) < Fraction(1,10)
    assert Fraction(301,2**438) + Fraction(1,2**3500) < Fraction(1,2**428)
    assert 50*2**372 < 2**378
    assert 1+378+6+31*438 < 14000
    print(json.dumps(dict(sufficient_rank=14000,first_clipping_depth=12,
                          second_clipping_depth=438,determinant_log2_upper=13963,
                          trace_columns=["a","b","j","component_count","mean_square"],
                          component_tests=rows),indent=2))


if __name__ == "__main__":
    main()
